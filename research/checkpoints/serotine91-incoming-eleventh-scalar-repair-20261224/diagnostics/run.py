from pathlib import Path
import hashlib,json,os,resource,subprocess,time
B=Path(__file__).resolve().parent;W=B/'work'
LEAN=Path('/tmp/p196-toolchain-recovery04/lean-4.19.0-linux/bin/lean')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(LEAN)=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
prep=json.loads((B/'PREPARATION.json').read_text())
for mod,row in prep['dependencies'].items():
 p=W/mod.replace('.','/');assert sha(p.with_suffix('.olean'))==row['object_sha256']
src=W/'P196/Direct196Nongrowth/ElevenSixFourteenIncomingEleventh.lean';obj=src.with_suffix('.olean')
assert sha(src)==prep['instrumented_source_sha256']
env=os.environ.copy();env['LEAN_PATH']=str(W);env['LEAN_SYSROOT']=str(LEAN.parent.parent)
env['LEAN_NUM_THREADS']='1';env['PATH']=str(LEAN.parent)+os.pathsep+env.get('PATH','')
def caps():
 resource.setrlimit(resource.RLIMIT_AS,(8589934592,8589934592))
 resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))
cmd=[str(LEAN),'-DwarningAsError=true','-j1','-o',str(obj),str(src)]
receipt={'status':'RUNNING_DIAGNOSTIC_ONLY','source_sha256':sha(src),'original_source_sha256':prep['source_sha256'],'compiler_sha256':sha(LEAN),'runtime_full_manifest_verified':False,'dependency_count':len(prep['dependencies']),'dependency_compilations':0,'dependency_replays':0,'command':cmd,'limits':{'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'threads':1}}
result=B/'RESULT.json';result.write_text(json.dumps(receipt,indent=2)+'\n')
start=time.monotonic()
with (B/'compile.log').open('wb') as log:
 p=subprocess.Popen(cmd,cwd=W,env=env,stdout=log,stderr=subprocess.STDOUT,preexec_fn=caps)
 receipt['pid']=p.pid;result.write_text(json.dumps(receipt,indent=2)+'\n')
 try:code=p.wait(timeout=1200)
 except subprocess.TimeoutExpired:p.kill();p.wait();code=124
receipt.update(status='COMPLETE_DIAGNOSTIC_ONLY',exit_code=code,seconds=time.monotonic()-start,log_bytes=(B/'compile.log').stat().st_size,log_sha256=sha(B/'compile.log'),object_sha256=sha(obj) if obj.exists() else None,object_bytes=obj.stat().st_size if obj.exists() else None)
receipt['import_objects_unchanged']=all(sha((W/mod.replace('.','/')).with_suffix('.olean'))==row['object_sha256']for mod,row in prep['dependencies'].items())
assert receipt['import_objects_unchanged'];result.write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt,indent=2),flush=True)
