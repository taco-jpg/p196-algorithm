from pathlib import Path
import hashlib,json,os,resource,signal,subprocess,sys,time
ROOT=Path('/workspace/scratch/494839441414')
P=ROOT/'root_terminal_five_lift';H=P/'host01';SOURCE=P/'lift_all_terminal_paths.py'
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
raw=SOURCE.read_bytes()
assert pin(raw)=={'git_blob': 'd092a8abff2ad15092403d36d040a3b947a14fdd', 'bytes': 8059, 'sha256': '2667dbf5de2e731018ca2d40d11f560f1b112e9fe06caa0506ade1e96dd94351'}
assert SOURCE.is_file() and not SOURCE.is_symlink()
assert not (P/'execution01').exists() and not (P/'execution01').is_symlink()
H.mkdir(exist_ok=False)
def limits():
 resource.setrlimit(resource.RLIMIT_AS,(1073741824,1073741824))
 resource.setrlimit(resource.RLIMIT_FSIZE,(67108864,67108864))
 resource.setrlimit(resource.RLIMIT_CORE,(0,0))
command=[sys.executable,str(SOURCE)];started=time.monotonic();termination=None
(H/'STARTED.json').write_text(json.dumps({'source':pin(raw),'command':command,'wall_seconds':30,'address_space_bytes':1073741824,'launch_attempts':1,'child_process_started':'NOT_YET_OBSERVED'},indent=2)+'\n')
child=None;rc=None;launch_error=None
try:
 with (H/'STDOUT.txt').open('xb') as out,(H/'STDERR.txt').open('xb') as err:
  child=subprocess.Popen(command,cwd=ROOT,stdout=out,stderr=err,start_new_session=True,preexec_fn=limits)
  try:rc=child.wait(timeout=30)
  except subprocess.TimeoutExpired:
   termination='OUTER_WALL_TIMEOUT'
   try:os.killpg(child.pid,signal.SIGKILL)
   except ProcessLookupError:pass
   rc=child.wait(timeout=5)
except BaseException as e:
 launch_error={'type':type(e).__name__,'message':str(e)}
 termination='LAUNCH_FAILED' if child is None else 'HOST_WAIT_FAILED'
 if child is not None:
  try:os.killpg(child.pid,signal.SIGKILL)
  except ProcessLookupError:pass
  try:rc=child.wait(timeout=5)
  except subprocess.TimeoutExpired:rc=None
finally:
 elapsed=time.monotonic()-started
 if elapsed>30 and termination is None:termination='POST_WAIT_DEADLINE_OVERRUN'
receipt={'source':pin(raw),'command':command,'returncode':rc,'termination':termination,'elapsed_seconds':elapsed,
 'stdout':pin((H/'STDOUT.txt').read_bytes()) if (H/'STDOUT.txt').exists() else None,
 'stderr':pin((H/'STDERR.txt').read_bytes()) if (H/'STDERR.txt').exists() else None,
 'wall_limit_seconds':30,'address_space_limit_bytes':1073741824,
 'launch_attempts':1,'child_process_started':child is not None,'error':launch_error}
result=P/'execution01/RESULT_DATA.json'
if result.is_file():receipt['result']=pin(result.read_bytes())
(H/'PROCESS.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt))
sys.exit(rc if termination is None and rc is not None else 125 if child is None else 124)
