from pathlib import Path
import hashlib,json,os,resource,subprocess,time
root=Path(__file__).resolve().parent
lean=Path('/workspace/scratch/3bf3583add39/p196_runtime/installed/lean-4.19.0-linux/bin/lean')
checker=Path('/workspace/scratch/3bf3583add39/p196_runtime/installed/bin/lean4checker')
digest=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
env=dict(os.environ,LEAN_PATH=str(root),LEAN_NUM_THREADS='1',PATH=str(lean.parent)+os.pathsep+os.environ['PATH'])
def limits():
 resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
 resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))
receipt={'module':'PhaseMass','source_sha256':digest(root/'PhaseMass.lean'),'mass_source_sha256':digest(root/'Mass.lean'),'limits':{'memory_bytes':8*1024**3,'wall_seconds':1200,'cpu_seconds':1200,'threads':1},'steps':[]}
for label,args in [('compile',[str(lean),'-j1','--root='+str(root),'-o','PhaseMass.olean','PhaseMass.lean']),('official_replay',[str(checker),'PhaseMass'])]:
 log=root/('phase-mass-'+label+'.log');start=time.monotonic()
 with log.open('w') as out:
  try:
   r=subprocess.run(args,cwd=root,env=env,stdout=out,stderr=subprocess.STDOUT,timeout=1200,preexec_fn=limits)
   status={'exit_code':r.returncode}
  except subprocess.TimeoutExpired: status={'exit_code':None,'timeout':True}
 status.update({'step':label,'seconds':time.monotonic()-start,'log_sha256':digest(log),'args':args})
 receipt['steps'].append(status)
 receipt['source_unchanged']=digest(root/'PhaseMass.lean')==receipt['source_sha256']
 if (root/'PhaseMass.olean').exists(): receipt['olean_sha256']=digest(root/'PhaseMass.olean')
 receipt['status']='PASS' if len(receipt['steps'])==2 and all(s['exit_code']==0 for s in receipt['steps']) and receipt['source_unchanged'] else 'PENDING_OR_FAILED'
 (root/'phase-mass-verification.json').write_text(json.dumps(receipt,indent=2)+'\n')
 print(json.dumps(status),flush=True)
 if status['exit_code']!=0:break
