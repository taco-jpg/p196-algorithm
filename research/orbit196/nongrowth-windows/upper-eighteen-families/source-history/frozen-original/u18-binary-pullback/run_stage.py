import hashlib,json,os,resource,subprocess,sys,time
from pathlib import Path
root=Path(__file__).resolve().parent
stage=sys.argv[1];cmd=sys.argv[2:]
source=root/os.environ.get('P196_STAGE_SOURCE','U18SeedDigits.lean')
env=dict(os.environ);env['LEAN_PATH']=str(root)+':/workspace/scratch/p196-manager599-recovery-20261229:/workspace/scratch/p196-manager599-recovery-20261229/review639-u18-four-ancestor/providers'
env['PATH']='/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/bin:'+env.get('PATH','')
(root/'logs').mkdir(exist_ok=True)
r={'stage':stage,'argv':cmd,'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'start_unix':time.time(),'cpu_limit_seconds':180,'wall_limit_seconds':210,'lean_path':env['LEAN_PATH']}
(root/'logs'/f'{stage}.started.json').write_text(json.dumps(r,indent=2)+'\n')
def limits():
 resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
 resource.setrlimit(resource.RLIMIT_CPU,(180,180))
 resource.setrlimit(resource.RLIMIT_STACK,(64*1024**2,64*1024**2))
start=time.monotonic()
with (root/'logs'/f'{stage}.log').open('wb') as log:
 try:
  p=subprocess.Popen(cmd,cwd=root,env=env,stdout=log,stderr=subprocess.STDOUT,preexec_fn=limits)
  r['pid']=p.pid
  (root/'logs'/f'{stage}.started.json').write_text(json.dumps(r,indent=2)+'\n')
  try:r['returncode']=p.wait(timeout=210)
  except subprocess.TimeoutExpired:
   p.kill();p.wait();r['returncode']='wall_timeout'
 except OSError as e:r['returncode']='launch_failed';r['launch_error']=str(e)
r['wall_seconds']=time.monotonic()-start;r['end_unix']=time.time()
u=resource.getrusage(resource.RUSAGE_CHILDREN)
r.update(child_user_seconds=u.ru_utime,child_system_seconds=u.ru_stime,maxrss_kib=u.ru_maxrss)
obj=source.with_suffix('.olean')
r['object_sha256']=hashlib.sha256(obj.read_bytes()).hexdigest() if obj.exists() else None
(root/'logs'/f'{stage}.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps(r),flush=True)
sys.exit(0 if r['returncode']==0 else 1)
