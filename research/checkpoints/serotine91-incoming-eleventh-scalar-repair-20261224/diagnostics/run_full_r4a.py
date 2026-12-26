from pathlib import Path
import hashlib,json,os,resource,subprocess,time,shutil
B=Path(__file__).resolve().parent;W=B/'work'
RUNTIME=Path('/workspace/scratch/efe76f9f3d86/manager181/local_runtime_recovery_0412/owned_instance_v2/runtime')
LEAN=RUNTIME/'toolchain/bin/lean';CHECKER=RUNTIME/'checker/.lake/build/bin/lean4checker'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(LEAN)=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert sha(CHECKER)=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
source=W/'P196/Direct196Nongrowth/ElevenSixFourteenIncomingEleventh.lean';obj=source.with_suffix('.olean');audit=source.parent/'ImportedAudit.lean'
if not (B/'ORIGINAL_INSTRUMENTED.lean.txt').exists():shutil.copyfile(source,B/'ORIGINAL_INSTRUMENTED.lean.txt')
shutil.copyfile(B/'IncomingEleventh.r4a.lean.txt',source);shutil.copyfile(B/'ImportedAudit.original-r1.lean.txt',audit)
assert sha(source)=='fbb0a13c8f60dd4afb92b45504ba646974d5aaee2cd025bd9630a6fd4828b828'
assert sha(audit)=='af933f405c895c000f38797ba87145ed370f6d1ae509948589a9be8101b3dfdb'
deps=json.loads((B/'PREPARATION.json').read_text())['dependencies']
def imports_ok():return all(sha((W/mod.replace('.','/')).with_suffix('.olean'))==row['object_sha256']for mod,row in deps.items())
assert imports_ok()
env=os.environ.copy();env['LEAN_PATH']=str(W);env['LEAN_SYSROOT']=str(LEAN.parent.parent);env['LEAN_NUM_THREADS']='1';env['PATH']=str(LEAN.parent)+os.pathsep+env.get('PATH','')
def caps():
 resource.setrlimit(resource.RLIMIT_AS,(8589934592,8589934592));resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))
rec={'status':'RUNNING_FULL_R4A_DIAGNOSTIC_CANONICAL_PENDING','source_sha256':sha(source),'audit_sha256':sha(audit),'compiler_sha256':sha(LEAN),'checker_sha256':sha(CHECKER),'runtime_full_manifest_verified':False,'compiler_location_changed':'Prior temporary toolchain disappeared; exact compiler hash verified in existing owned_instance_v2. No files in that runtime modified.','dependency_count':len(deps),'old_compilations':0,'old_replays':0,'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'threads':1,'records':[]}
result=B/'FULL_R4A_RESULT.json';result.write_text(json.dumps(rec,indent=2)+'\n')
stages=[('compile',[str(LEAN),'-DwarningAsError=true','-j1','-o',str(obj),str(source)]),('replay',[str(CHECKER),'-v','P196.Direct196Nongrowth.ElevenSixFourteenIncomingEleventh']),('audit',[str(LEAN),'-DwarningAsError=true','-j1',str(audit)])]
for name,cmd in stages:
 start=time.monotonic();log=B/f'full-r4a-{name}.log';before=sha(obj)if obj.exists()else None
 with log.open('wb') as out:
  p=subprocess.Popen(cmd,cwd=W,env=env,stdout=out,stderr=subprocess.STDOUT,preexec_fn=caps)
  try:code=p.wait(timeout=1200)
  except subprocess.TimeoutExpired:p.kill();p.wait();code=124
 row={'stage':name,'command':cmd,'exit_code':code,'seconds':time.monotonic()-start,'log_sha256':sha(log),'log_bytes':log.stat().st_size,'input_object_sha256':before if name!='compile'else None,'object_sha256':sha(obj)if obj.exists()else None,'object_bytes':obj.stat().st_size if obj.exists()else None}
 rec['records'].append(row);rec['imports_unchanged']=imports_ok();assert rec['imports_unchanged']
 if name!='compile' and code==0:assert sha(obj)==before
 rec['status']='FAILED_FULL_R4A_DIAGNOSTIC'if code else 'RUNNING_FULL_R4A_DIAGNOSTIC_CANONICAL_PENDING'
 result.write_text(json.dumps(rec,indent=2)+'\n');print(json.dumps(row),flush=True)
 if code:break
else:
 rec['status']='PASS_FULL_R4A_LOCAL_COMPILE_REPLAY_FULL3_AUDIT_CANONICAL_PENDING';result.write_text(json.dumps(rec,indent=2)+'\n');print(rec['status'],flush=True)
