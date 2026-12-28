from pathlib import Path
import json,hashlib,subprocess,os,resource,time
B=Path('/workspace/scratch/root64-refined-public-tactic-localization127');B.mkdir(exist_ok=False)
def fp(p):
 b=Path(p).read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
source='''import Lean
example (n : Nat) (h : n = 0) : n = 0 := by
  run_tac do
    let handle ← IO.FS.Handle.mk "/dev/stdout" .append
    handle.putStr "P196_REFINED_PUBLIC_PROGRESS SMOKE_BEGIN\\n"
    handle.flush
  exact h
'''
(B/'MARKER_SMOKE.lean').write_text(source)
R=Path('/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4')
env=dict(os.environ);env['LEAN_PATH']=str(R/'lib/lean');env['LD_LIBRARY_PATH']=str(R/'lib/lean')
cpu=min(os.sched_getaffinity(0))
def setup():
 os.setsid();os.sched_setaffinity(0,{cpu});resource.setrlimit(resource.RLIMIT_AS,(8589934592,)*2);resource.setrlimit(resource.RLIMIT_CPU,(60,)*2);resource.setrlimit(resource.RLIMIT_STACK,(67108864,)*2)
cmd=[str(R/'bin/lean'),'-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false','-o',str(B/'MARKER_SMOKE.olean'),'MARKER_SMOKE.lean']
start=time.monotonic()
with (B/'MARKER_SMOKE.log').open('ab') as out:
 p=subprocess.run(cmd,cwd=B,env=env,stdout=out,stderr=subprocess.STDOUT,preexec_fn=setup,timeout=60)
r={'schema':1,'purpose':'Instrumentation API smoke test only; no mathematical supplier or native admission','command':cmd,'source':fp(B/'MARKER_SMOKE.lean'),'returncode':p.returncode,'seconds':time.monotonic()-start,'log':fp(B/'MARKER_SMOKE.log'),'output':(B/'MARKER_SMOKE.log').read_text(),'maxrss_kib':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'diagnostic_only':True,'native_acceptance':False}
if (B/'MARKER_SMOKE.olean').exists():r['object']=fp(B/'MARKER_SMOKE.olean')
(B/'MARKER_SMOKE_RESULT.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps(r))
