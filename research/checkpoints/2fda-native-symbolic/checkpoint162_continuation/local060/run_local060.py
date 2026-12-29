from pathlib import Path
import os,json,hashlib,subprocess,fcntl,time
R=Path('/tmp/p196-2fda-cp162-hosted');C=R/'local060-control';B=Path('/tmp/p196-2fda-local060/p196-2fda-native162')
def pin(b):return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
frozen=json.loads((R/'local060-source-commit.json').read_bytes());cfgbytes=(C/'native162-inputs.json').read_bytes();assert pin(cfgbytes)==frozen['config']
assert pin((C/'native162_driver.py').read_bytes())['blob']=='26cba655829a0c4b45ae26cd4f9b99f78fc19b7a'
cfg=json.loads(cfgbytes);assert len(cfg['targets'])==4 and len(cfg['parents'])==338
assert all(t['prior_source_invocation_count']==0 for t in cfg['targets'])
assert json.loads((B/'evidence/materialization.json').read_bytes())['status']=='PASSED'
assert pin((B/'evidence/runtime.json').read_bytes())['blob']=='14d25144ebb93e8236d7d0ca6933bf0ae707383f'
assert pin((B/'evidence/current-runtime-payload-qualification.json').read_bytes())['blob']=='567034e6102b45ce1ee4c7dac0b2db6dccf985f7'
record={'schema':'p196.cp162.local060.exclusive-native-reservation.v1','source_commit':frozen['commit'],'config':frozen['config'],'targets':[t['source'] for t in cfg['targets']],'status':'WAITING_SHARED_COMPILE_LOCK','prior_source_invocations':0,'accepted_provider_compilations':0,'accepted_provider_replays':0,'lock_path':'/workspace/p196-lean419-compile.lock'}
fd=os.open(R/'local060-reservation.json',os.O_CREAT|os.O_EXCL|os.O_WRONLY,0o600);os.write(fd,(json.dumps(record,indent=2)+'\n').encode());os.close(fd)
lock=open(record['lock_path'],'a+');wait_start=time.monotonic()
while True:
 try:fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB);break
 except BlockingIOError:time.sleep(0.5)
record.update(status='RUNNING',lock_wait_seconds=time.monotonic()-wait_start);(R/'local060-current-state.json').write_text(json.dumps(record,indent=2)+'\n')
env=dict(os.environ,RUNNER_TEMP='/tmp/p196-2fda-local060',GITHUB_REPOSITORY='taco-jpg/p196-algorithm')
for k in ('GH_TOKEN','GITHUB_TOKEN','LEAN_SYSROOT','LD_LIBRARY_PATH'):env.pop(k,None)
allowed=os.sched_getaffinity(0);cpu=2 if 2 in allowed else min(allowed);os.sched_setaffinity(0,{cpu})
code=1
try:
 for t in cfg['targets']:
  print(json.dumps({'next_target':t['key'],'source_commit':frozen['commit']}),flush=True)
  subprocess.run(['python3',str(C/'native162_driver.py'),'target',t['key']],cwd='/tmp',env=env,check=True)
 result=subprocess.run(['python3',str(C/'native162_driver.py'),'summary'],cwd='/tmp',env=env);code=result.returncode;record.update(status='FINISHED',summary_exit=code)
except BaseException as e:
 record.update(status='LAUNCHER_FAILED',error=repr(e));raise
finally:
 (R/'local060-current-state.json').write_text(json.dumps(record,indent=2)+'\n');fcntl.flock(lock,fcntl.LOCK_UN);lock.close()
raise SystemExit(code)
