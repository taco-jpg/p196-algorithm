"""Required unchanged import rebuild after the runtime cache reset."""
import hashlib, json, os, resource, subprocess, time
from pathlib import Path
root=Path('/tmp/p196_e764_direct196')
src=root/'lean/P196/Foundations/LychrelDigitSums.lean'
assert hashlib.sha256(src.read_bytes()).hexdigest()=='ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57'
out=Path(__file__).parent
old=root/'foundation_build.log'
if old.exists():
    (out/'foundation_attempt01_timeout.log').write_bytes(old.read_bytes())
    (out/'foundation_attempt01_timeout.json').write_text(json.dumps({'status':'UNACCEPTED_DEPENDENCY_BUILD','failure':'outer wait timed out at300 seconds','child_exit_code':None,'source_git_blob':'8a865176625283648a8a20dd2411ed77670eb0a2'},indent=2)+'\n')
def limits():
    resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
    resource.setrlimit(resource.RLIMIT_CPU,(1200,1205))
lean='/workspace/scratch/3bf3583add39/p196_runtime/installed/lean-4.19.0-linux/bin/lean'
cmd=[lean,'-j1','-o',str(src.with_suffix('.olean')),'-i',str(src.with_suffix('.ilean')),str(src)]
log=out/'foundation_attempt02.log'
start=time.time()
with log.open('w') as f:
    p=subprocess.Popen(cmd,cwd=root/'lean',env=dict(os.environ,LEAN_PATH=str(root/'lean')),stdout=f,stderr=subprocess.STDOUT,preexec_fn=limits)
    try:
        code=p.wait(timeout=1500)
        timeout=False
    except subprocess.TimeoutExpired:
        p.kill()
        code=p.wait()
        timeout=True
receipt=dict(status='DEPENDENCY_BUILD_ONLY',command=cmd,source_git_blob='8a865176625283648a8a20dd2411ed77670eb0a2',source_sha256=hashlib.sha256(src.read_bytes()).hexdigest(),exit_code=code,timeout=timeout,elapsed_seconds=time.time()-start,object_exists=src.with_suffix('.olean').exists(),object_sha256=hashlib.sha256(src.with_suffix('.olean').read_bytes()).hexdigest() if src.with_suffix('.olean').exists() else None,log_sha256=hashlib.sha256(log.read_bytes()).hexdigest())
(out/'foundation_attempt02.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt))
print(log.read_text()[-1800:])
