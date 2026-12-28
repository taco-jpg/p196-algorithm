from pathlib import Path
import json,hashlib,os,resource,signal,subprocess,time
P=Path(__file__).resolve().parent;D=P/'diagnostic_selector';D.mkdir(exist_ok=True)
src=(P/'SeventeenOneU26OneElevenThirteenElevenExclusion.lean').read_text()
a=src.index('private theorem selected_pair');b=src.index('private theorem one_ap_bound')
piece=src[a:b].replace('private theorem selected_pair','theorem selected_pair_diagnostic',1).replace('  omega','  trace_state\n  omega',1)
text='import SeventeenOneU26OneFiftyTwoPairs2829\nopen P196.Research.SeventeenOneU26OneFiftyTwoPairs2829\nset_option autoImplicit false\nset_option Elab.async false\n'+piece
(D/'SelectedPairDiagnostic.lean').write_text(text)
R=Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
lean=R/'lean4/bin/lean';assert hashlib.sha256(lean.read_bytes()).hexdigest()=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
# Read the existing runner's literal import directories without executing it.
import ast
tree=ast.parse((P/'verify_three_stages.py').read_text());paths=[]
for node in ast.walk(tree):
 if isinstance(node,ast.Constant) and isinstance(node.value,str) and node.value.startswith('/workspace/scratch/') and Path(node.value).is_dir():paths.append(node.value)
paths+=['/workspace/scratch/audit-seventeen-one-u26-one-fiftytwo-pairs-0001','/workspace/scratch/p196-manager365-native-recovery/exact38/objects',str(R/'lean4/lib/lean')]
env=dict(os.environ);env['LEAN_PATH']=os.pathsep.join(dict.fromkeys(paths));env['LD_LIBRARY_PATH']=str(R/'lean4/lib/lean');env['PATH']=str(R/'lean4/bin')+os.pathsep+env.get('PATH','')
def setup():
 os.setsid();os.sched_setaffinity(0,{min(os.sched_getaffinity(0))});resource.setrlimit(resource.RLIMIT_AS,(8589934592,8589934592));resource.setrlimit(resource.RLIMIT_CPU,(60,60));resource.setrlimit(resource.RLIMIT_STACK,(67108864,67108864))
 (D/'resource.json').write_text(json.dumps({'cpu':list(resource.getrlimit(resource.RLIMIT_CPU)),'memory':list(resource.getrlimit(resource.RLIMIT_AS)),'stack':list(resource.getrlimit(resource.RLIMIT_STACK)),'affinity':sorted(os.sched_getaffinity(0))})+'\n')
cmd=[str(lean),'-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false','SelectedPairDiagnostic.lean'];start=time.monotonic();timed=False
with (D/'compile.log').open('xb') as log:
 p=subprocess.Popen(cmd,cwd=D,env=env,stdout=log,stderr=subprocess.STDOUT,preexec_fn=setup)
 try:rc=p.wait(timeout=60)
 except subprocess.TimeoutExpired:timed=True;os.killpg(p.pid,signal.SIGKILL);rc=p.wait()
j={'schema':1,'status':'SELECTOR_DIAGNOSTIC_ONLY','command':cmd,'returncode':rc,'seconds':time.monotonic()-start,'timed_out':timed,'source_sha256':hashlib.sha256(text.encode()).hexdigest(),'log_sha256':hashlib.sha256((D/'compile.log').read_bytes()).hexdigest(),'no_object_requested':True,'no_native_admission':True};(D/'DIAGNOSTIC_RECEIPT.json').write_text(json.dumps(j,indent=2)+'\n');print(json.dumps(j));print((D/'compile.log').read_text())
