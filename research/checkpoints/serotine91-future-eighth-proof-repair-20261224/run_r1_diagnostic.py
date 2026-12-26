from pathlib import Path
import hashlib,json,os,resource,subprocess,time,re
B=Path(__file__).resolve().parent;W=B/'work'
RUNTIME=Path('/workspace/scratch/efe76f9f3d86/manager181/local_runtime_recovery_0412/owned_instance_v2/runtime')
LEAN=RUNTIME/'toolchain/bin/lean';CHECKER=RUNTIME/'checker/.lake/build/bin/lean4checker'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(LEAN)=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert sha(CHECKER)=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
module='P196.Direct196Nongrowth.ElevenSixFourteenFutureEighthCuts'
source=W/(module.replace('.','/')+'.lean');obj=source.with_suffix('.olean');audit=W/'ImportedAudit.lean'
source.write_bytes((B/'ElevenSixFourteenFutureEighthCuts.r1.lean.txt').read_bytes())
audit.write_bytes((B/'ImportedAudit.lean.txt').read_bytes())
assert sha(source)=='cbb56adff4a95a2753244a21eecee8c525a08c2f205afcc20e7990ec13a88081'
assert sha(audit)=='12c06dc3e2ef05eec16e069cc59536c591409607134ada62ea915624a711b293'
expected=json.loads((B/'EXPECTED_IMPORTS.json').read_text())
def imports_ok():
 return all(sha(W/(mod.replace('.','/')+ext))==row[key] for mod,row in expected.items()for ext,key in [('.lean','source_sha256'),('.olean','object_sha256'),('.trace','trace_sha256')] if key in row)
assert imports_ok()
closure=set()
def visit(mod):
 for dep in re.findall(r'^import\s+([\w.]+)',(W/(mod.replace('.','/')+'.lean')).read_text(),re.M):
  if dep.startswith('P196.')and dep not in closure:closure.add(dep);visit(dep)
visit(module);assert closure==set(expected),(closure^set(expected))
env=os.environ.copy();env['LEAN_PATH']=str(W);env['LEAN_SYSROOT']=str(LEAN.parent.parent);env['LEAN_NUM_THREADS']='1';env['PATH']=str(LEAN.parent)+os.pathsep+env.get('PATH','')
def caps():
 resource.setrlimit(resource.RLIMIT_AS,(8589934592,8589934592));resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))
rec={'status':'RUNNING_R1_DIAGNOSTIC_CANONICAL_PENDING','source_sha256':sha(source),'audit_sha256':sha(audit),'compiler_sha256':sha(LEAN),'checker_sha256':sha(CHECKER),'runtime_full_manifest_verified':False,'dependency_count':len(expected),'recursive_import_closure_exact':True,'old_compilations':0,'old_replays':0,'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'threads':1,'warning_as_error':True,'records':[]}
result=B/'R1_DIAGNOSTIC_RESULT.json';result.write_text(json.dumps(rec,indent=2)+'\n')
for name,cmd in [('compile',[str(LEAN),'-DwarningAsError=true','-j1','-o',str(obj),str(source)]),('replay',[str(CHECKER),'-v',module]),('audit',[str(LEAN),'-DwarningAsError=true','-j1',str(audit)])]:
 start=time.monotonic();log=B/f'r1-{name}.log';before=sha(obj)if obj.exists()else None
 with log.open('wb')as out:
  p=subprocess.Popen(cmd,cwd=W,env=env,stdout=out,stderr=subprocess.STDOUT,preexec_fn=caps)
  try:code=p.wait(timeout=1200)
  except subprocess.TimeoutExpired:p.kill();p.wait();code=124
 row={'stage':name,'command':cmd,'exit_code':code,'seconds':time.monotonic()-start,'log_sha256':sha(log),'log_bytes':log.stat().st_size,'input_object_sha256':before if name!='compile'else None,'object_sha256':sha(obj)if obj.exists()else None,'object_bytes':obj.stat().st_size if obj.exists()else None}
 rec['records'].append(row);rec['imports_unchanged']=imports_ok();assert rec['imports_unchanged']
 if name!='compile'and code==0:assert sha(obj)==before
 rec['status']='FAILED_R1_DIAGNOSTIC'if code else'RUNNING_R1_DIAGNOSTIC_CANONICAL_PENDING'
 result.write_text(json.dumps(rec,indent=2)+'\n');print(json.dumps(row),flush=True)
 if code:break
else:
 rec['status']='PASS_R1_LOCAL_COMPILE_REPLAY_FULL2_AUDIT_CANONICAL_PENDING';result.write_text(json.dumps(rec,indent=2)+'\n');print(rec['status'],flush=True)
