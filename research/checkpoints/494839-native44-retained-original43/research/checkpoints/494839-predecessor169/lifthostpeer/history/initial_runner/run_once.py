from pathlib import Path
import hashlib,json,os,resource,signal,subprocess,sys,time
ROOT=Path('/workspace/scratch/494839441414')
P=ROOT/'root_fourth_chosen_lift';H=P/'host01';SOURCE=P/'lift_saved_paths.py'
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
raw=SOURCE.read_bytes()
assert pin(raw)=={'git_blob':'4a31c7ee969e1f1d35c7723843e2d3d65cad38ba','bytes':9487,'sha256':'f42ec6363c10b8127930dcdb1898295b4d1747f44815c9ff07dc245ff8c120cb'}
assert SOURCE.is_file() and not SOURCE.is_symlink()
assert not (P/'execution01').exists() and not (P/'execution01').is_symlink()
H.mkdir(exist_ok=False)
def limits():
 resource.setrlimit(resource.RLIMIT_AS,(1073741824,1073741824))
 resource.setrlimit(resource.RLIMIT_FSIZE,(67108864,67108864))
 resource.setrlimit(resource.RLIMIT_CORE,(0,0))
command=[sys.executable,str(SOURCE)];started=time.monotonic();termination=None
(H/'STARTED.json').write_text(json.dumps({'source':pin(raw),'command':command,'wall_seconds':30,'address_space_bytes':1073741824,'child_invocations':1},indent=2)+'\n')
with (H/'STDOUT.txt').open('xb') as out,(H/'STDERR.txt').open('xb') as err:
 child=subprocess.Popen(command,cwd=ROOT,stdout=out,stderr=err,start_new_session=True,preexec_fn=limits)
 try:rc=child.wait(timeout=30)
 except subprocess.TimeoutExpired:
  termination='OUTER_WALL_TIMEOUT';os.killpg(child.pid,signal.SIGKILL);rc=child.wait()
receipt={'source':pin(raw),'command':command,'returncode':rc,'termination':termination,'elapsed_seconds':time.monotonic()-started,
 'stdout':pin((H/'STDOUT.txt').read_bytes()),'stderr':pin((H/'STDERR.txt').read_bytes()),'wall_limit_seconds':30,'address_space_limit_bytes':1073741824,'child_invocations':1}
result=P/'execution01/RESULT_DATA.json'
if result.is_file():receipt['result']=pin(result.read_bytes())
(H/'PROCESS.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt))
sys.exit(rc if termination is None else 124)
