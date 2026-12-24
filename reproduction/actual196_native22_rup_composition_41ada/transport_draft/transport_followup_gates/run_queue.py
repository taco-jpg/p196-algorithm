#!/usr/bin/env python3
"""Serial first checks of the owned follow-up modules; exact accepted imports are reused."""
from pathlib import Path
import contextlib,fcntl,hashlib,importlib.util,json,os,shutil,subprocess,sys,time
R=Path('/workspace/scratch/41adaf5a294f/post_v13_defect_delta')
M=R/'transport_followup_gates/manifest.json'
OUT=R/'transport_followup_gates'
def sha(p):
 with p.open('rb')as f:return hashlib.file_digest(f,'sha256').hexdigest()
def copy_exact(src,dst):
 dst.parent.mkdir(parents=True,exist_ok=True)
 if dst.exists():
  if sha(src)!=sha(dst):raise RuntimeError('history drift '+str(dst))
  return
 tmp=dst.with_name(dst.name+'.copy_pending');shutil.copyfile(src,tmp)
 if sha(tmp)!=sha(src):raise RuntimeError('copy mismatch')
 os.replace(tmp,dst)
def mirror_tree(src,dst):
 if src.exists():
  for p in src.rglob('*'):
   if p.is_file():copy_exact(p,dst/p.relative_to(src))
def save(p,x):
 primary=Path('/tmp/p196_41ada_transport_followup_queue');primary.mkdir(exist_ok=True)
 target=primary/p.name;q=target.with_suffix('.tmp');q.write_text(json.dumps(x,indent=2)+'\n');os.replace(q,target)
 try:
  q=p.with_suffix('.tmp');q.write_bytes(target.read_bytes());os.replace(q,p)
 except OSError as e:
  if e.errno!=28:raise
  print('Workspace ENOSPC; primary queue receipt retained at '+str(target),flush=True)
spec=importlib.util.spec_from_file_location('first_replay',R/'run_first_transport_replay.py')
H=importlib.util.module_from_spec(spec);spec.loader.exec_module(H)
env=os.environ.copy();T=R.parent/'toolchains/lean-4.19.0-linux'
env['LD_LIBRARY_PATH']='/tmp/p196_41ada_runtime_io_repair:'+str(T/'lib')+':'+str(T/'lib/lean')
rows=json.loads(M.read_text())['rows']
lock=(OUT/'queue.lock').open('w');fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
rec={'schema':'p196-owned-transport-followup-check-queue-v1','manifest_sha256':sha(M),'status':'RUNNING','rows':[],'solver_or_RUP_execution':False,'prior_incident':'/tmp/p196_41ada_hint_order_enospc/forensic.json','official_primary':'/tmp/p196_41ada_transport_followup_first_replays','resume_requires_full_closure_and_log_hashes':True}
save(OUT/'queue.json',rec)
for row in rows:
 p=Path(row['path']);obj=p.with_suffix('.olean');short=row['short']
 if sha(p)!=row['sha256']:raise RuntimeError('source drift')
 stage=Path('/tmp/p196_41ada_transport_followup_first_replays')
 stage.mkdir(parents=True,exist_ok=True)
 mirror_tree(stage/'transport_kernel_verification'/short,R/'transport_kernel_verification'/short)
 item={'index':row['index'],'module':row['module'],'source_sha256':row['sha256'],'status':'PENDING'}
 rec['rows'].append(item);save(OUT/'queue.json',rec)
 attempts=sorted((R/row['group']).glob('attempt_*/receipt.json'))
 good=[]
 for q in attempts:
  z=json.loads(q.read_text())
  if z.get('status')=='COMPILER_SUCCESS'and z.get('source_sha256')==row['sha256']and obj.exists()and sha(obj)==z.get('object_sha256'):good.append((q,z))
 if not good:
  if any(json.loads(t.read_text()).get('source_sha256')==row['sha256'] for t in attempts):raise RuntimeError('unchanged prior incomplete compile '+short)
  if os.statvfs(R).f_bavail*os.statvfs(R).f_frsize<32*1024**2:raise RuntimeError('32MiB output reserve')
  with (OUT/(short+'.compile.log')).open('w')as log:
   rc=subprocess.run([sys.executable,str(R/'run_local_new_module.py'),row['module'],'--group',row['group'],'--seconds','1200','--stack-kib','262144'],env=env,stdout=log,stderr=subprocess.STDOUT).returncode
  q=sorted((R/row['group']).glob('attempt_*/receipt.json'))[-1];z=json.loads(q.read_text())
  if rc or z.get('status')!='COMPILER_SUCCESS':
   item.update(status='FAILED_OR_INCOMPLETE',compile_receipt=str(q));rec['status']='STOPPED_FOR_DIAGNOSTIC';save(OUT/'queue.json',rec);raise RuntimeError('compile '+short)
  good=[(q,z)]
 q,z=good[-1];item.update(compile_receipt=str(q),object_sha256=z['object_sha256'],status='COMPILED')
 save(OUT/'queue.json',rec)
 H.TARGETS[short]=(row['space'],row['endpoints'],row['sha256'],z['object_sha256'])
 passed=[]
 for q2 in (R/'transport_kernel_verification'/short).glob('attempt_*/receipt.json'):
  z2=json.loads(q2.read_text())
  if z2.get('status')=='PASS'and z2.get('before')==H.closure(row['module'])and z2.get('after')==z2.get('before'):
   for st in z2['steps']:
    if st['returncode']!=0 or sha(q2.parent/(st['stage']+'.log'))!=st['log_sha256']:raise RuntimeError('saved log or status drift')
   passed.append((q2,z2))
 if not passed:
  old=sys.argv;sys.argv=[str(R/'run_first_transport_replay.py'),short]
  try:
   mirror_tree(R/'transport_kernel_verification'/short,stage/'transport_kernel_verification'/short)
   H.D=stage
   with (stage/(short+'.first_replay.log')).open('w')as log,contextlib.redirect_stdout(log):H.main()
   mirror_tree(stage/'transport_kernel_verification'/short,R/'transport_kernel_verification'/short)
   H.D=R
  finally:sys.argv=old;H.D=R
  q2=sorted((R/'transport_kernel_verification'/short).glob('attempt_*/receipt.json'))[-1];z2=json.loads(q2.read_text())
  if z2.get('status')!='PASS':
   item.update(status='FAILED_OR_INCOMPLETE',official_receipt=str(q2));rec['status']='STOPPED_FOR_DIAGNOSTIC';save(OUT/'queue.json',rec);raise RuntimeError('official '+short)
  passed=[(q2,z2)]
 q2,z2=passed[-1];item.update(status='PASS',official_receipt=str(q2));save(OUT/'queue.json',rec)
 print(json.dumps({'index':row['index'],'status':'PASS','compile_seconds':z.get('wall_seconds'),'replay_seconds':z2['steps'][0]['seconds']}),flush=True)
rec['status']='PASS';rec['completed']=len(rows);save(OUT/'queue.json',rec)
