import argparse, pathlib, subprocess, os, time, json, resource, hashlib
p=argparse.ArgumentParser();p.add_argument('module');p.add_argument('--stage',choices=['compile','replay','audit'],default='compile');p.add_argument('--attempt',default='01');a=p.parse_args()
root=pathlib.Path('/workspace/scratch/28b42a0e9b1e/work/lean'); out=root.parent/'verification'/a.module.split('.')[-1];out.mkdir(parents=True,exist_ok=True)
lean='/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean'; checker='/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker';src=root/pathlib.Path(a.module.replace('.','/')+'.lean');obj=src.with_suffix('.olean')
env=os.environ.copy();env['LEAN_PATH']=str(root)+':/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/lib/lean';env['LEAN_NUM_THREADS']='1';env['PATH']='/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin:'+env['PATH']
if a.stage=='compile':cmd=[lean,'-j1','-DautoImplicit=false','-DElab.async=false','-o',str(obj),str(src)]
elif a.stage=='replay':cmd=[checker,'-v',a.module]
else:cmd=[lean,'-j1','-DautoImplicit=false','-DElab.async=false',str(root/'Audit.lean')]
def pre():
 resource.setrlimit(resource.RLIMIT_AS,(3*1024**3,3*1024**3));resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest() if p.exists() else None
rec={'module':a.module,'stage':a.stage,'command':cmd,'cwd':str(root),'LEAN_PATH':env['LEAN_PATH'],'source_sha256':digest(src),'object_sha256_before':digest(obj),'address_space_limit_bytes':3*1024**3,'timeout_seconds':1200,'lean_version':subprocess.run([lean,'--version'],capture_output=True,text=True).stdout.strip()}
start=time.monotonic();log=out/(a.stage+a.attempt+'.log')
with log.open('w') as f:
 try:r=subprocess.run(cmd,cwd=root,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=1200,preexec_fn=pre);rec['exit_code']=r.returncode
 except subprocess.TimeoutExpired:rec['exit_code']='timeout'
rec.update(seconds=time.monotonic()-start,source_sha256_after=digest(src),object_sha256_after=digest(obj),log_sha256=digest(log))
(out/(a.stage+a.attempt+'.json')).write_text(json.dumps(rec,indent=2)+'\n');print(json.dumps(rec,indent=2));print(log.read_text()[-15000:])
