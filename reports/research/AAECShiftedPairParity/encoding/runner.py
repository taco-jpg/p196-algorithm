"""Check one preserved consumer against its exact recovered import closure."""
from pathlib import Path
import hashlib,json,os,re,resource,subprocess,sys,time

BASE=Path('/workspace/scratch/aaec22e94ece')
ROOT=Path('/tmp/p196_aaec_shifted_parity_encoding_gate/overlay')
CONTRACT=ROOT.parent/'DEPENDENCIES.json'
RUNTIME=Path('/workspace/scratch/3bf3583add39/p196_runtime/installed')
def sha(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
contract=json.loads(CONTRACT.read_text())
target=next(t for t in contract['targets'] if t['module'].split('.')[-1]==sys.argv[1])
SOURCE=Path(target['source']); OBJECT=SOURCE.with_suffix('.olean'); MODULE=target['module']
deps=[d for d in contract['dependencies'] if d['module'] in target['dependency_modules']]
assert len(deps)==len(target['dependency_modules'])
def intact():
    return all(sha(d[k])==d[k+'_sha256'] for d in deps for k in ['source','object'])
assert intact() and sha(SOURCE)==target['source_sha256']==sha(target['original_source'])
assert not OBJECT.exists(), 'Do not replace an existing object or repeat an accepted phase.'
assert not re.search(r'\b(?:sorry|admit|axiom|native_decide|run_cmd|run_elab|unsafe|implemented_by)\b',SOURCE.read_text())
compiler=RUNTIME/'lean-4.19.0-linux/bin/lean'; checker=RUNTIME/'bin/lean4checker'
assert sha(compiler)=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert sha(checker)=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
RUN=ROOT/'verification'/MODULE.split('.')[-1]/sys.argv[2]
RUN.mkdir(parents=True,exist_ok=False)
reserve=RUN/'receipt_reserve.bin';reserve.write_bytes(b'\0'*(4*1024**2))
for stage in ['compile','kernel_replay']:(RUN/(stage+'.exit_slot')).write_bytes(b' '*8192)
(RUN/'source.lean').write_bytes(SOURCE.read_bytes());(RUN/'runner.py').write_bytes(Path(__file__).read_bytes())
env=dict(os.environ,LEAN_PATH=str(ROOT),LEAN_SYSROOT=str(RUNTIME/'lean-4.19.0-linux'),LEAN_NUM_THREADS='1')
rec=dict(module=MODULE,source=str(SOURCE),source_sha256=sha(SOURCE),dependencies=deps,
    contract_sha256=sha(CONTRACT),runner_sha256=sha(__file__),
    compiler_sha256=sha(compiler),checker_sha256=sha(checker),
    environment={k:env[k] for k in ['LEAN_PATH','LEAN_SYSROOT','LEAN_NUM_THREADS']},
    limits=dict(threads=1,address_space_bytes=8*1024**3,cpu_seconds_per_command=1200,wall_seconds_per_command=1200),
    full_repository_gate=False,dependency_rebuilds=0,historical_process_resumed=False,
    steps=[],active_step=None,passed=False)
def write(path,data):
    tmp=path.with_name(path.name+'.tmp')
    try:tmp.write_text(json.dumps(data,indent=2)+'\n');tmp.replace(path)
    except OSError as e:
        if e.errno!=28 or not reserve.exists():raise
        reserve.unlink();tmp.write_text(json.dumps(data,indent=2)+'\n');tmp.replace(path)
def save():write(RUN/'receipt.json',rec)
def limits():
    os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
    resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
    resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))
save();compiled=None
for stage,cmd in [('compile',[str(compiler),'-j1','-DwarningAsError=true','-o',str(OBJECT),str(SOURCE)]),
                  ('kernel_replay',['/usr/bin/stdbuf','-oL','-eL',str(checker),'-v',MODULE])]:
    rec['active_step']=stage;save();start=time.monotonic()
    with (RUN/(stage+'.log')).open('w') as log:
        proc=subprocess.Popen(cmd,cwd=ROOT,env=env,preexec_fn=limits,stdout=log,stderr=subprocess.STDOUT)
        print(json.dumps({'started':stage,'module':MODULE,'pid':proc.pid}),flush=True)
        while True:
            left=1200-(time.monotonic()-start)
            if left<=0:proc.kill();native=proc.wait();code=124;break
            try:native=proc.wait(timeout=min(10,left));code=native;break
            except subprocess.TimeoutExpired:
                beat=dict(step=stage,seconds=time.monotonic()-start)
                try:
                    p=Path('/proc')/str(proc.pid);raw=(p/'stat').read_text();a=raw[raw.rfind(')')+2:].split()
                    beat['cpu_seconds']=(int(a[11])+int(a[12]))/os.sysconf('SC_CLK_TCK')
                    beat['status']={k:v.strip() for line in (p/'status').read_text().splitlines() if ':' in line for k,v in [line.split(':',1)] if k in ['State','VmRSS','VmSize']}
                except (OSError,ValueError,IndexError):pass
                write(RUN/'heartbeat.json',beat);print(json.dumps(beat),flush=True)
    step=dict(name=stage,command=cmd,exit=code,native_returncode=native,seconds=time.monotonic()-start)
    encoded=json.dumps(step).encode();assert len(encoded)<8192
    def slot():
        with (RUN/(stage+'.exit_slot')).open('r+b') as f:
            f.write(encoded+b' '*(8192-len(encoded)));f.flush();os.fsync(f.fileno())
    try:slot()
    except OSError as e:
        if e.errno!=28 or not reserve.exists():raise
        reserve.unlink();slot()
    rec['steps'].append(step);rec['active_step']=None;save();print(json.dumps(step),flush=True)
    if code:
        print((RUN/(stage+'.log')).read_text()[-10000:],flush=True)
        if reserve.exists():reserve.unlink()
        raise SystemExit(1)
    if stage=='compile':compiled=sha(OBJECT)
text=(RUN/'compile.log').read_text().replace('\n ',' ')
axioms={n:[s.strip() for s in (a or '').split(',') if s.strip()] for n,a in
    re.findall(r"'([^']+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)",text)}
rec.update(axioms=axioms,object_sha256=sha(OBJECT),source_unchanged=sha(SOURCE)==target['source_sha256']==sha(target['original_source']),
    dependencies_unchanged=intact(),contract_unchanged=sha(CONTRACT)==rec['contract_sha256'],object_unchanged_during_replay=sha(OBJECT)==compiled)
rec['passed']=(rec['source_unchanged'] and rec['dependencies_unchanged'] and rec['contract_unchanged'] and rec['object_unchanged_during_replay']
    and set(axioms)==set(target['endpoints']) and all(set(a)<={'propext','Classical.choice','Quot.sound'} for a in axioms.values()))
save()
if reserve.exists():reserve.unlink()
print(json.dumps({'passed':rec['passed'],'receipt':str(RUN/'receipt.json'),'receipt_sha256':sha(RUN/'receipt.json')}),flush=True)
raise SystemExit(0 if rec['passed'] else 1)
