#!/usr/bin/env python3
"""Serial first checks of disjoint saved-hint intervals; resumes only completed receipts."""
from pathlib import Path
import contextlib,fcntl,hashlib,importlib.util,json,os,subprocess,sys,time
R=Path('/workspace/scratch/41adaf5a294f/post_v13_defect_delta')
M=R/'saved_hint_order_batches/manifest.json'
OUT=R/'saved_hint_order_batches'
def sha(p):
 with p.open('rb')as f:return hashlib.file_digest(f,'sha256').hexdigest()
def save(p,x):
 q=p.with_suffix('.tmp');q.write_text(json.dumps(x,indent=2)+'\n');os.replace(q,p)
spec=importlib.util.spec_from_file_location('first_replay',R/'run_first_transport_replay.py')
H=importlib.util.module_from_spec(spec);spec.loader.exec_module(H)
env=os.environ.copy();T=R.parent/'toolchains/lean-4.19.0-linux'
env['LD_LIBRARY_PATH']='/tmp/p196_41ada_runtime_io_repair:'+str(T/'lib')+':'+str(T/'lib/lean')
rows=json.loads(M.read_text())['rows']
lock=(OUT/'queue.lock').open('w');fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
rec={'schema':'p196-disjoint-hint-order-check-queue-v1','manifest_sha256':sha(M),'status':'RUNNING','rows':[],'solver_or_RUP_execution':False}
save(OUT/'queue.json',rec)
for row in rows:
 p=Path(row['path']);obj=p.with_suffix('.olean');short='SavedHintOrder.Part'+str(row['index']).zfill(3)
 if sha(p)!=row['sha256']:raise RuntimeError('source drift')
 item={'index':row['index'],'module':row['module'],'source_sha256':row['sha256'],'status':'PENDING'}
 rec['rows'].append(item);save(OUT/'queue.json',rec)
 attempts=sorted((R/row['group']).glob('attempt_*/receipt.json'))
 good=[]
 for q in attempts:
  z=json.loads(q.read_text())
  if z.get('status')=='COMPILER_SUCCESS'and z.get('source_sha256')==row['sha256']and obj.exists()and sha(obj)==z.get('object_sha256'):good.append((q,z))
 if not good:
  if attempts:raise RuntimeError('unreviewed prior failed compile '+short)
  if os.statvfs(R).f_bavail*os.statvfs(R).f_frsize<32*1024**2:raise RuntimeError('32MiB output reserve')
  with (OUT/(short+'.compile.log')).open('w')as log:
   rc=subprocess.run([sys.executable,str(R/'run_local_new_module.py'),row['module'],'--group',row['group'],'--seconds','1200','--stack-kib','262144'],env=env,stdout=log,stderr=subprocess.STDOUT).returncode
  q=sorted((R/row['group']).glob('attempt_*/receipt.json'))[-1];z=json.loads(q.read_text())
  if rc or z.get('status')!='COMPILER_SUCCESS':
   item.update(status='FAILED_OR_INCOMPLETE',compile_receipt=str(q));rec['status']='STOPPED_FOR_DIAGNOSTIC';save(OUT/'queue.json',rec);raise RuntimeError('compile '+short)
  good=[(q,z)]
 q,z=good[-1];item.update(compile_receipt=str(q),object_sha256=z['object_sha256'],status='COMPILED')
 save(OUT/'queue.json',rec)
 H.TARGETS[short]=('SavedHintOrder',['range'+str(row['index']).zfill(3)+'_checked'],row['sha256'],z['object_sha256'])
 passed=[]
 for q2 in (R/'transport_kernel_verification'/short).glob('attempt_*/receipt.json'):
  z2=json.loads(q2.read_text())
  if z2.get('status')=='PASS'and z2.get('before',{}).get(row['module'])=={'source':row['sha256'],'object':z['object_sha256']}:passed.append((q2,z2))
 if not passed:
  old=sys.argv;sys.argv=[str(R/'run_first_transport_replay.py'),short]
  try:
   with (OUT/(short+'.first_replay.log')).open('w')as log,contextlib.redirect_stdout(log):H.main()
  finally:sys.argv=old
  q2=sorted((R/'transport_kernel_verification'/short).glob('attempt_*/receipt.json'))[-1];z2=json.loads(q2.read_text())
  if z2.get('status')!='PASS':
   item.update(status='FAILED_OR_INCOMPLETE',official_receipt=str(q2));rec['status']='STOPPED_FOR_DIAGNOSTIC';save(OUT/'queue.json',rec);raise RuntimeError('official '+short)
  passed=[(q2,z2)]
 q2,z2=passed[-1];item.update(status='PASS',official_receipt=str(q2));save(OUT/'queue.json',rec)
 print(json.dumps({'index':row['index'],'status':'PASS','compile_seconds':z.get('wall_seconds'),'replay_seconds':z2['steps'][0]['seconds']}),flush=True)
rec['status']='PASS';rec['completed']=len(rows);save(OUT/'queue.json',rec)
