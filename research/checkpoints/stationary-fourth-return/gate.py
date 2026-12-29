import sys, subprocess, pathlib, os, hashlib, time, resource, json, re
from pathlib import Path
top=Path.cwd()
root=(top/'shared').resolve()
imports=root/'decimal-stationary/lean/.lake/S159/lib'
lean=(root/'lean-4.19.0-linux/bin/lean').resolve()
checker=(root/'rot-checker/.lake/build/bin/lean4checker').resolve()
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(lean)=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert sha(checker)=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
env=dict(os.environ,LEAN_PATH=str(top/'lib')+':'+str(imports),LEAN_NUM_THREADS='1',PATH=str(lean.parent)+':'+os.environ['PATH'])
def limit():
    os.sched_setaffinity(0,[min(os.sched_getaffinity(0))])
    for r,v in [(resource.RLIMIT_CPU,1200),(resource.RLIMIT_AS,8*1024**3),(resource.RLIMIT_STACK,64*1024**2)]:resource.setrlimit(r,(v,v))
name=sys.argv[1]
mod=name
src=Path('src')/Path(mod.replace('.','/')+'.lean')
obj=Path('lib')/Path(mod.replace('.','/')+'.olean')
out=Path('evidence')/name/sys.argv[2]
out.mkdir(parents=True,exist_ok=False)
(out/(name+'.lean.txt')).write_bytes(src.read_bytes())
ends=re.findall(r'^#print axioms (\S+)',src.read_text(),re.M)
assert ends
audit=out/'Audit.lean.txt'
audit.write_text('import '+mod+'\n'+'\n'.join('#check '+'UniformSixRelaxationProbe.'+mod+'.'+n+'\n#print axioms '+'UniformSixRelaxationProbe.'+mod+'.'+n for n in ends)+'\n')
record={'module':mod,'LEAN_PATH':env['LEAN_PATH'],'source_sha256':sha(src),'compiler_sha256':sha(lean),'checker_sha256':sha(checker),'actions':[]}
def run(stage,argv):
    print(stage,flush=True)
    start=time.monotonic()
    log=out/(stage+'.log')
    with log.open('wb') as f:
        proc=subprocess.run(argv,cwd=top,stdout=f,stderr=subprocess.STDOUT,env=env,preexec_fn=limit,timeout=1210)
    action=dict(stage=stage,cmd=[str(v) for v in argv],exit=proc.returncode,elapsed=time.monotonic()-start,log_sha256=sha(log))
    if obj.exists():action['object_sha256']=sha(obj)
    record['actions'].append(action)
    (out/'run.json').write_text(json.dumps(record,indent=2)+'\n')
    print(log.read_text()[:4500],flush=True)
    print(proc.returncode,round(action['elapsed'],3),flush=True)
    if proc.returncode:sys.exit(proc.returncode)
    return log.read_text()
build=run('compile',[lean,'-j1','-DwarningAsError=true','-R','src','-o',obj,src])
orig=sha(obj)
run('replay',[checker,mod])
assert sha(obj)==orig
inspected=run('audit',[lean,'-j1','-DwarningAsError=true',audit])
assert sha(obj)==orig and sha(src)==record['source_sha256']
for log in [build,inspected]:
    found=re.findall(r"'([\w.]+)' depends on axioms: \[([^\]]*)\]",log)
    plain=re.findall(r"'([\w.]+)' does not depend on any axioms",log)
    assert sorted([m.split('.')[-1] for m,v in found]+[m.split('.')[-1] for m in plain])==sorted(ends),(found,plain,ends)
    assert all(set(x.strip() for x in v.split(','))<=set(['propext','Classical.choice','Quot.sound']) for m,v in found)
record.update(status='PASS',object_sha256=orig,object_bytes=obj.stat().st_size,endpoints=ends)
(out/'run.json').write_text(json.dumps(record,indent=2)+'\n')
print('PASS',name,orig)

