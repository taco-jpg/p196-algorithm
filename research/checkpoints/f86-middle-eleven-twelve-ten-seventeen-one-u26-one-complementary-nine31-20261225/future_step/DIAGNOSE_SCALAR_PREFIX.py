from pathlib import Path
import json,hashlib,os,resource,signal,subprocess,time
P=Path(__file__).resolve().parent;D=P/'diagnostic_scalar_prefix';D.mkdir()
module='ComplementaryFutureNineStep'
src=(P/(module+'.lean')).read_text();text=src[:src.index('theorem future_nine_step_with_polarity')]
text+='\n#print axioms finite_zero\n#print axioms finite_one\nend P196.Research.'+module+'\n'
(D/'ScalarPrefixDiagnostic.lean').write_text(text)
R=Path('/workspace/scratch/p196-manager365-native-recovery/runtime36');F=Path('/workspace/scratch/p196-manager365-native-recovery/exact38/objects')
lean=R/'lean4/bin/lean';foundation=F/'P196/Foundations/LychrelDigitSums.olean'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(lean)=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert sha(foundation)=='a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4'
env=dict(os.environ);env['LEAN_PATH']=os.pathsep.join([str(F),str(R/'lean4/lib/lean')]);env['LD_LIBRARY_PATH']=str(R/'lean4/lib/lean');env['PATH']=str(R/'lean4/bin')+os.pathsep+env.get('PATH','')
def setup():
 os.setsid();os.sched_setaffinity(0,{min(os.sched_getaffinity(0))});resource.setrlimit(resource.RLIMIT_AS,(8589934592,8589934592));resource.setrlimit(resource.RLIMIT_CPU,(60,60));resource.setrlimit(resource.RLIMIT_STACK,(67108864,67108864))
 (D/'resource.json').write_text(json.dumps({'cpu':list(resource.getrlimit(resource.RLIMIT_CPU)),'memory':list(resource.getrlimit(resource.RLIMIT_AS)),'stack':list(resource.getrlimit(resource.RLIMIT_STACK)),'affinity':sorted(os.sched_getaffinity(0))})+'\n')
cmd=[str(lean),'-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false','ScalarPrefixDiagnostic.lean'];start=time.monotonic();timed=False
with (D/'compile.log').open('xb') as log:
 p=subprocess.Popen(cmd,cwd=D,env=env,stdout=log,stderr=subprocess.STDOUT,preexec_fn=setup)
 try:rc=p.wait(timeout=60)
 except subprocess.TimeoutExpired:timed=True;os.killpg(p.pid,signal.SIGKILL);rc=p.wait()
assert (P/(module+'.lean')).read_text()==src and sha(foundation)=='a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4'
j={'schema':1,'status':'SCALAR_PREFIX_DIAGNOSTIC_ONLY','command':cmd,'returncode':rc,'seconds':time.monotonic()-start,'timed_out':timed,'source_sha256':hashlib.sha256(text.encode()).hexdigest(),'log_sha256':sha(D/'compile.log'),'no_object_requested':True,'no_native_admission':True};(D/'DIAGNOSTIC_RECEIPT.json').write_text(json.dumps(j,indent=2)+'\n');print(json.dumps(j));print((D/'compile.log').read_text())
