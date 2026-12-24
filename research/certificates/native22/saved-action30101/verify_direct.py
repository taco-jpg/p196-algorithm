from pathlib import Path
import hashlib,json,os,resource,shutil,subprocess,time

root=Path(__file__).resolve().parent
toolchain=Path('/workspace/scratch/41adaf5a294f/toolchains/lean-4.19.0-linux')
dep=Path('/workspace/scratch/41adaf5a294f/post_v13_defect_delta/local_lean')
relative=Path('P196/FoldedDFAMonitor/Native22Refutation')
for ext in ['lean','olean']:
    p=relative/('RupComposition.'+ext)
    shutil.copyfile(dep/p,root/'lean'/p)
source=root/'lean'/relative/'SavedRupDirect30101.lean'
out=source.with_suffix('.olean')
command=[str(toolchain/'bin/lean'),'-DwarningAsError=true','-o',str(out),str(source)]
env=os.environ.copy()
env['LEAN_PATH']=str(root/'lean')
env['LEAN_NUM_THREADS']='1'
def limits():
    resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
started=time.monotonic()
log=root/'logs'/'compile_direct.log'
receipt={'status':'RUNNING','command':command,'cwd':str(root/'lean'),
    'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
    'source_bytes':source.stat().st_size,
    'environment':{k:env[k] for k in ['LEAN_PATH','LEAN_NUM_THREADS']},
    'timeout_seconds':1200,'address_space_limit_bytes':8*1024**3,
    'dependency':{ext:hashlib.sha256((root/'lean'/relative/('RupComposition.'+ext)).read_bytes()).hexdigest() for ext in ['lean','olean']}}
(root/'logs'/'compile_direct.json').write_text(json.dumps(receipt,indent=2)+'\n')
with log.open('w') as f:
    try:
        r=subprocess.run(command,cwd=root/'lean',env=env,stdout=f,stderr=subprocess.STDOUT,timeout=1200,preexec_fn=limits)
        receipt['returncode']=r.returncode
        receipt['status']='COMPILED' if r.returncode==0 else 'FAILED'
    except subprocess.TimeoutExpired:
        receipt['status']='TIMEOUT';receipt['returncode']=None
receipt['seconds']=time.monotonic()-started
receipt['log_sha256']=hashlib.sha256(log.read_bytes()).hexdigest()
if out.exists():
    receipt['object_sha256']=hashlib.sha256(out.read_bytes()).hexdigest()
    receipt['object_bytes']=out.stat().st_size
(root/'logs'/'compile_direct.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt,indent=2))
print(log.read_text()[-12000:])
