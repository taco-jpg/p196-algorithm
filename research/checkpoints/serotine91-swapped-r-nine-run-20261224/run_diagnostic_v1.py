from pathlib import Path
import hashlib,json,os,resource,subprocess,time
BASE=Path(__file__).resolve().parent
DIAG=BASE/'diagnostics'/'v1'
prep=json.loads((DIAG/'PREPARATION.json').read_text())
WORK=Path(prep['work'])
RUNTIME=Path('/workspace/scratch/efe76f9f3d86/manager181/local_runtime_recovery_0412/owned_instance_v2/runtime')
LEAN=RUNTIME/'toolchain/bin/lean'
CHECKER=RUNTIME/'checker/.lake/build/bin/lean4checker'
MODULE=prep['module'];SOURCE=Path(prep['source']['path']);AUDIT=Path(prep['audit']['path']);OBJECT=SOURCE.with_suffix('.olean')
def pin(p):
 b=p.read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
assert pin(LEAN)=={'bytes':8880,'sha256':'92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'}
assert pin(CHECKER)['sha256']=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
def imports_exact():
 return all(pin(Path(row['path']))=={'bytes':row['bytes'],'sha256':row['sha256']} for m in prep['imports'].values() for row in m['files'].values())
assert imports_exact()
assert pin(SOURCE)=={k:prep['source'][k]for k in ['bytes','sha256']}
assert pin(AUDIT)=={k:prep['audit'][k]for k in ['bytes','sha256']}
assert not (DIAG/'RESULT.json').exists()
(DIAG/'source.lean.txt').write_bytes(SOURCE.read_bytes())
(DIAG/'audit.lean.txt').write_bytes(AUDIT.read_bytes())
env=os.environ.copy();env['LEAN_PATH']=str(WORK);env['LEAN_SYSROOT']=str(LEAN.parent.parent);env['LEAN_NUM_THREADS']='1';env['PATH']=str(LEAN.parent)+os.pathsep+env.get('PATH','')
def caps():
 resource.setrlimit(resource.RLIMIT_AS,(8589934592,8589934592))
 resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))
result={'status':'RUNNING_LOCAL_NEW_SOURCE_DIAGNOSTIC','module':MODULE,'source':pin(SOURCE),'audit':pin(AUDIT),'lean':pin(LEAN),'checker':pin(CHECKER),'runtime_full_manifest_verified':False,'imports':len(prep['imports']),'old_compilations':0,'old_replays':0,'ref_mutations':0,'shared_runtime_modified':False,'canonical_acceptance_claim':False,'records':[]}
def save():(DIAG/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n')
save()
for name,command in [('compile',[str(LEAN),'-DwarningAsError=true','-j1','-o',str(OBJECT),str(SOURCE)]),('replay',[str(CHECKER),'-v',MODULE]),('audit',[str(LEAN),'-DwarningAsError=true','-j1',str(AUDIT)])]:
 log=DIAG/(name+'.log');assert not log.exists()
 before=pin(OBJECT) if OBJECT.exists()else None
 start=time.monotonic()
 with log.open('wb') as out:
  proc=subprocess.Popen(command,cwd=WORK,env=env,stdout=out,stderr=subprocess.STDOUT,preexec_fn=caps)
  print(json.dumps({'stage':name,'pid':proc.pid,'started':True}),flush=True)
  try:code=proc.wait(timeout=1200)
  except subprocess.TimeoutExpired:proc.kill();proc.wait();code=124
 record={'stage':name,'command':command,'exit_code':code,'seconds':time.monotonic()-start,'log':{'path':str(log),**pin(log)},'input_object':before if name!='compile'else None,'object':pin(OBJECT) if OBJECT.exists()else None,'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'threads':1,'warning_as_error':True}
 result['records'].append(record);assert imports_exact()
 if name!='compile'and code==0:assert pin(OBJECT)==before
 save();print(json.dumps(record),flush=True)
 if code:
  result['status']='FAILED_LOCAL_NEW_SOURCE_DIAGNOSTIC';save();raise SystemExit(1)
result['status']='PASS_LOCAL_FULL3_DIAGNOSTIC_CANONICAL_PENDING';save()
print(result['status'],flush=True)
