import hashlib,json,os,pathlib,resource,subprocess,sys,time
root=pathlib.Path(__file__).resolve().parent
module=sys.argv[1]
runtime=pathlib.Path('/workspace/scratch/3bf3583add39/p196_runtime/installed')
env=os.environ.copy()
env['PATH']=str(runtime/'lean-4.19.0-linux/bin')+':'+env['PATH']
env['LEAN_NUM_THREADS']='1'
env['LEAN_PATH']=str(root)+':'+str(root/'deps')
def limit():
    resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
    resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))
    os.sched_setaffinity(0,{max(os.sched_getaffinity(0))})
log=root/(module+'-build.log')
start=time.monotonic()
with log.open('w') as out:
    r=subprocess.run([str(runtime/'lean-4.19.0-linux/bin/lean'),'-o',module+'.olean',module+'.lean'],cwd=root,env=env,stdout=out,stderr=subprocess.STDOUT,preexec_fn=limit,timeout=1250)
receipt={'module':module,'exit_code':r.returncode,'seconds':time.monotonic()-start,'source_sha256':hashlib.sha256((root/(module+'.lean')).read_bytes()).hexdigest(),'log_sha256':hashlib.sha256(log.read_bytes()).hexdigest()}
if r.returncode==0:
    receipt['object_sha256']=hashlib.sha256((root/(module+'.olean')).read_bytes()).hexdigest()
(root/(module+'-build.json')).write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt),flush=True)
print(log.read_text(),flush=True)
sys.exit(r.returncode)
