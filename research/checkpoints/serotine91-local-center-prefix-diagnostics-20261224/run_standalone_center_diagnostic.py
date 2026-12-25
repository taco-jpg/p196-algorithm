from pathlib import Path
import hashlib,json,os,resource,subprocess,time
ROOT=Path(__file__).resolve().parent
WORK=ROOT/'standalone_center_diagnostic'
LEAN=Path('/tmp/p196-toolchain-recovery04/lean-4.19.0-linux/bin/lean')
CHECKER=Path('/workspace/scratch/efe76f9f3d86/manager181/local_runtime_recovery_0412/owned_instance_v2/runtime/checker/.lake/build/bin/lean4checker')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(LEAN)=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert sha(CHECKER)=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
source=WORK/'P196/Direct196Nongrowth/ElevenSixFourteenAfterFourCenterCore.lean'
obj=source.with_suffix('.olean')
env=os.environ.copy();env['LEAN_PATH']=str(WORK);env['LEAN_SYSROOT']=str(LEAN.parent.parent)
env['PATH']=str(LEAN.parent)+os.pathsep+env.get('PATH','')
def limits():
 resource.setrlimit(resource.RLIMIT_AS,(8589934592,8589934592))
 resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))
receipt={'status':'COMPLETE_STANDALONE_CENTER_LOCAL_DIAGNOSTIC_REMOTE_GENUINE_GATE_PENDING',
 'source_sha256':sha(source),'compiler_sha256':sha(LEAN),'checker_sha256':sha(CHECKER),
 'full_runtime_manifest_verified':False,'dependency_compilations':0,'dependency_replays':0,
 'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'threads':1,'stages':[]}
for name,cmd in [('compile',[str(LEAN),'-DwarningAsError=true','-j1','-o',str(obj),str(source)]),
                 ('replay',[str(CHECKER),'-v','P196.Direct196Nongrowth.ElevenSixFourteenAfterFourCenterCore']),('audit',[str(LEAN),'-DwarningAsError=true','-j1',str(source.parent/'ImportedAudit.lean')])]:
 start=time.monotonic()
 try:
  p=subprocess.run(cmd,cwd=WORK,env=env,capture_output=True,timeout=1200,preexec_fn=limits)
  code=p.returncode;data=p.stdout+p.stderr
 except subprocess.TimeoutExpired as e:
  code=124;data=(e.stdout or b'')+(e.stderr or b'')
 log=ROOT/('standalone_center_'+name+'.log');log.write_bytes(data)
 receipt['stages'].append({'name':name,'exit_code':code,'seconds':time.monotonic()-start,
  'log_bytes':len(data),'log_sha256':sha(log),'object_sha256':sha(obj) if obj.exists() else None})
 (ROOT/'STANDALONE_CENTER_DIAGNOSTIC_RESULT.json').write_text(json.dumps(receipt,indent=2)+'\n')
 print(name,code,data.decode(errors='replace')[:6000],flush=True)
 if code:break
 if name=='compile':before=sha(obj)
 else:assert sha(obj)==before
