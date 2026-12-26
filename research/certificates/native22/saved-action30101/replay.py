from pathlib import Path
import hashlib,json,os,resource,subprocess,sys,time
root=Path(__file__).resolve().parent
toolchain=Path('/workspace/scratch/41adaf5a294f/toolchains/lean-4.19.0-linux')
checker=Path('/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker')
stage=sys.argv[1]
assert stage in ['dependency','direct','audit']
env=os.environ.copy()
env['PATH']=str(toolchain/'bin')+os.pathsep+env['PATH']
env['LEAN_PATH']=str(root/'lean')
env['LEAN_NUM_THREADS']='1'
module='P196.FoldedDFAMonitor.Native22Refutation.'+('RupComposition' if stage=='dependency' else 'SavedRupDirect30101')
if stage=='audit':
    source=root/'lean'/'Audit30101.lean'
    source.write_text('import P196.FoldedDFAMonitor.Native22Refutation.SavedRupDirect30101\n#print axioms Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep30101Direct.saved_local_unsat\n#print axioms Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep30101Direct.saved_clause_entailment\n')
    command=[str(toolchain/'bin/lean'),'-DwarningAsError=true',str(source)]
else:
    command=[str(checker),'--verbose',module]
def limits():
    resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
receipt={'status':'RUNNING','command':command,'cwd':str(root/'lean'),'stage':stage,
    'timeout_seconds':1200,'address_space_limit_bytes':8*1024**3,
    'checker_sha256':hashlib.sha256(checker.read_bytes()).hexdigest(),
    'environment':{k:env[k] for k in ['LEAN_PATH','LEAN_NUM_THREADS']}}
for ext in ['lean','olean']:
    p=root/'lean'/Path(module.replace('.','/')).with_suffix('.'+ext)
    receipt[ext+'_sha256']=hashlib.sha256(p.read_bytes()).hexdigest()
log=root/'logs'/f'{stage}.log'
record=root/'logs'/f'{stage}.json'
record.write_text(json.dumps(receipt,indent=2)+'\n')
start=time.monotonic()
with log.open('w') as f:
    try:
        r=subprocess.run(command,cwd=root/'lean',env=env,stdout=f,stderr=subprocess.STDOUT,timeout=1200,preexec_fn=limits)
        receipt['returncode']=r.returncode
        receipt['status']='PASSED' if r.returncode==0 else 'FAILED'
    except subprocess.TimeoutExpired:
        receipt['status']='TIMEOUT';receipt['returncode']=None
receipt['seconds']=time.monotonic()-start
receipt['log_sha256']=hashlib.sha256(log.read_bytes()).hexdigest()
record.write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt,indent=2))
print(log.read_text()[-8000:])
