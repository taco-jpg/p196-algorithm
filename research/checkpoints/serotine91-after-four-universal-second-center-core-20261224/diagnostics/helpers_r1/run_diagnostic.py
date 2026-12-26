from pathlib import Path
import hashlib,json,os,resource,subprocess,time
p=Path(__file__).resolve().parent
plan=json.loads((p/'PLAN.json').read_text())
def limit():
 resource.setrlimit(resource.RLIMIT_AS,(plan['memory_limit_bytes'],plan['memory_limit_bytes']))
 resource.setrlimit(resource.RLIMIT_CPU,(plan['cpu_limit_seconds'],plan['cpu_limit_seconds']))
env=dict(os.environ)
env.update(plan['environment'])
t=time.monotonic();timed=False
with (p/'compile.log').open('wb') as log:
 try:
  proc=subprocess.run(plan['command'],cwd=p,env=env,stdout=log,stderr=subprocess.STDOUT,preexec_fn=limit,timeout=plan['wall_timeout_seconds'])
  code=proc.returncode
 except subprocess.TimeoutExpired:
  code=124;timed=True
elapsed=time.monotonic()-t
raw=(p/'compile.log').read_bytes()
result={'status':'DIAGNOSTIC_ONLY_FULL_RUNTIME_UNBOUND','exit_code':code,'timed_out':timed,'duration_seconds':elapsed,'log':{'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest()},'compiler_processes':1,'old_native_executions':0,'canonical_acceptance_claim':False}
obj=p/'UniversalSecondCenterHelpersDiagnostic.olean'
if obj.exists():
 b=obj.read_bytes();result['diagnostic_object']={'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
(p/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result))
