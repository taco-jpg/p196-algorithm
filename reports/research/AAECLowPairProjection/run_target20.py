import hashlib, json, os, re, resource, subprocess, sys, time
from pathlib import Path

ROOT = Path('/workspace/scratch/aaec22e94ece')
HERE = ROOT / 'native-lowpair'
BASE = ROOT / 'native-accepted-overlay'
MODULE = 'P196.UniformCapGluing.RightLowPairProjection'
SOURCE = HERE / (MODULE.replace('.', '/') + '.lean')
LEAN = ROOT / 'lean-4.19.0-linux/bin/lean'
CHECKER = ROOT / 'lean4checker/.lake/build/bin/lean4checker'
manifest = json.loads((ROOT / 'native-accepted-manifest.json').read_text())
attempt = HERE / sys.argv[1]
attempt.mkdir(exist_ok=False)
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
assert sha(LEAN) == '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert sha(CHECKER) == '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
deps = {}
def visit(module):
    if not module.startswith('P196.') or module in deps:
        return
    row = manifest['modules'][module]
    base = BASE / module.replace('.', '/')
    pins = {'source_sha256': sha(base.with_suffix('.lean')), 'olean_sha256': sha(base.with_suffix('.olean'))}
    assert pins['source_sha256'] == row['source_sha256'], module
    assert pins['olean_sha256'] == row['olean_sha256'], module
    deps[module] = pins
    local = HERE / module.replace('.', '/')
    local.parent.mkdir(parents=True,exist_ok=True)
    for suffix in ['.lean','.olean']:
        dst=local.with_suffix(suffix)
        src=base.with_suffix(suffix)
        if dst.exists():
            assert dst.is_symlink() and dst.resolve()==src.resolve(),dst
        else:
            dst.symlink_to(src)
    for dep in row['imports']:
        visit(dep)
for module in re.findall(r'^import\s+(\S+)', SOURCE.read_text(), re.M):
    visit(module)
report = {'schema':'p196.native.low-pair-projection.v1','module':MODULE,'source_sha256':sha(SOURCE),
          'runner_sha256':sha(__file__),'lean_sha256':sha(LEAN),'checker_sha256':sha(CHECKER),
          'official_checker_commit':'e11f65c651edd58d68ba260015d2bfde5102cd7f',
          'accepted_dependency_source_objects':deps,'dependency_rebuilds':0,'steps':[],
          'P196_decided':False,'status':'RUNNING'}
(attempt/'SOURCE.lean').write_bytes(SOURCE.read_bytes())
def save():
    (attempt/'REPORT.json').write_text(json.dumps(report,indent=2)+'\n')
save()
def limits():
    resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
    resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))
    resource.setrlimit(resource.RLIMIT_FSIZE,(128*1024**2,128*1024**2))
env = dict(os.environ, LEAN_PATH=str(HERE)+':'+str(BASE),
           LEAN_SYSROOT=str(ROOT/'lean-4.19.0-linux'), LEAN_NUM_THREADS='1')
for stage,command in [('compile',[str(LEAN),'-j1','-DwarningAsError=true','-o',str(SOURCE.with_suffix('.olean')),str(SOURCE)]),
                      ('kernel_replay',[str(CHECKER),MODULE])]:
    log = attempt/(stage+'.log')
    start = time.monotonic()
    try:
        with log.open('w') as stream:
            result = subprocess.run(command,cwd=HERE,env=env,stdout=stream,stderr=subprocess.STDOUT,preexec_fn=limits,timeout=1200)
        code = result.returncode
    except subprocess.TimeoutExpired:
        code = 'WALL_TIMEOUT_1200'
    report['steps'].append({'step':stage,'command':command,'exit':code,'seconds':time.monotonic()-start,
                            'log_sha256':sha(log),'child_maxrss_kib':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss})
    assert sha(SOURCE)==report['source_sha256']
    if code != 0:
        report['status']='FAILED';save();print(json.dumps(report['steps'][-1]));print(log.read_text());sys.exit(1)
    if stage=='compile':
        report['olean_sha256']=sha(SOURCE.with_suffix('.olean'))
    else:
        assert sha(SOURCE.with_suffix('.olean'))==report['olean_sha256']
    save()
text = (attempt/'compile.log').read_text()
axioms={n:[x.strip() for x in a.split(',') if x.strip()] for n,a in re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]",text)}
for name in re.findall(r"'([^']+)' does not depend on any axioms",text):
    axioms[name]=[]
expected={'N76RightLowPairProjection.'+x for x in ['low_pair_table_size','low_pair_table_membership','physical_low_pair_projection','right228_low_pair_projection']}
assert set(axioms)==expected,(axioms,expected)
assert all(set(a)<={'propext','Quot.sound','Classical.choice'} for a in axioms.values())
for module,pins in deps.items():
    base=BASE/module.replace('.','/')
    assert sha(base.with_suffix('.lean'))==pins['source_sha256']
    assert sha(base.with_suffix('.olean'))==pins['olean_sha256']
report.update(status='PASS',axioms=axioms,source_and_dependencies_unchanged=True)
save()
print(json.dumps({'status':report['status'],'source_sha256':report['source_sha256'],'olean_sha256':report['olean_sha256'],
                  'dependencies_reused':len(deps),'report_sha256':sha(attempt/'REPORT.json'),'steps':report['steps'],'axioms':axioms},indent=2))
