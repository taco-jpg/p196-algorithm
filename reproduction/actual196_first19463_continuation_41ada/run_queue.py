#!/usr/bin/env python3
"""First serial gates for the 211 frozen first-pattern parts; no accepted import replay."""
from pathlib import Path
import argparse,contextlib,fcntl,hashlib,importlib.util,json,os,shutil,subprocess,sys,time
if not __debug__:raise RuntimeError('Python optimization is forbidden')
ROOT=Path('/workspace/scratch/41adaf5a294f');D=ROOT/'post_v13_defect_delta'
OUT=ROOT/'post_v13_defect_delta/first_pattern19463_instances';M=OUT/'manifest.json'
TMP=Path('/tmp/p196_41ada_first19463_instances');TMP.mkdir(parents=True,exist_ok=True)
PIN={'manifest':'35bf4a313ad52427ee4a09802d76317912404fde5620416353c1ba7940a89808','compile':'6ee27e9c234503df175b952861ae528f1b2b3b89b6dadf0afe4766c3976a045d','replay':'623ee63fdbbd34b4ccf09038344bdfe8c06d96fadda71d2156e14ecd3570a359','core_receipt':'09c22d0e9ebfbeb1e62b30dddcca3370b3ceb6c28920fc0fe49547f60d2720e6','lean':'92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023','checker':'4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'}
CORE='P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core'
CR=D/'transport_kernel_verification/FirstPattern19463Instances.Core/attempt_0001/receipt.json'
def sha(p):
 with Path(p).open('rb')as f:return hashlib.file_digest(f,'sha256').hexdigest()
RUNNER_SHA=sha(Path(__file__))
def expect(x,msg):
 if not x:raise RuntimeError(msg)
def exact_copy(src,dst):
 dst.parent.mkdir(parents=True,exist_ok=True)
 if dst.exists():expect(sha(src)==sha(dst),'history drift '+str(dst));return
 q=dst.with_name(dst.name+'.copy_pending');shutil.copyfile(src,q)
 expect(sha(src)==sha(q),'copy mismatch');os.replace(q,dst)
def mirror(src,dst):
 if src.exists():
  for p in src.rglob('*'):
   if p.is_file():exact_copy(p,dst/p.relative_to(src))
def save(rec):
 data=(json.dumps(rec,indent=2)+'\n').encode();q=TMP/'queue.json.next';q.write_bytes(data);os.replace(q,TMP/'queue.json')
 try:
  q=OUT/'queue.json.next';q.write_bytes(data);os.replace(q,OUT/'queue.json')
 except OSError as e:
  if e.errno!=28:raise
  print('ENOSPC: exact primary queue remains '+str(TMP/'queue.json'),flush=True)
expect(sha(M)==PIN['manifest'],'manifest pin')
expect(sha(D/'run_local_new_module.py')==PIN['compile'],'compile helper pin')
expect(sha(D/'run_first_transport_replay.py')==PIN['replay'],'replay helper pin')
expect(sha(CR)==PIN['core_receipt'],'Core receipt pin')
spec=importlib.util.spec_from_file_location('first_replay',D/'run_first_transport_replay.py');H=importlib.util.module_from_spec(spec);spec.loader.exec_module(H)
core=json.loads(CR.read_text());expect(core['status']=='PASS' and core['before']==core['after'],'Core verdict')
CORE_INPUTS=core['before']
def guards():
 expect(sha(Path(__file__))==RUNNER_SHA,'runner changed')
 expect(sha(M)==PIN['manifest'],'manifest changed')
 expect(sha(D/'run_local_new_module.py')==PIN['compile'],'compile helper changed')
 expect(sha(D/'run_first_transport_replay.py')==PIN['replay'],'replay helper changed')
 expect(sha(H.T/'bin/lean')==PIN['lean'] and sha(H.C)==PIN['checker'],'runtime changed')
 expect(sha(CR)==PIN['core_receipt'] and H.closure(CORE)==CORE_INPUTS,'accepted Core/import closure changed')
 for st in core['steps']:
  expect(st['returncode']==0 and sha(CR.parent/(st['stage']+'.log'))==st['log_sha256'],'Core log changed')
def official_valid(path,row):
 z=json.loads(path.read_text());current=H.closure(row['module'])
 expect(z.get('status')=='PASS' and z.get('before')==current and z.get('after')==current,'saved official closure/verdict mismatch')
 expect(z.get('checker_sha256')==PIN['checker'] and z.get('compiler_sha256')==PIN['lean'],'saved runtime pin')
 expect(z.get('endpoints')==row['endpoints'],'saved endpoint set')
 expect([s['stage']for s in z['steps']]==['official_kernel_replay','imported_axiom_audit'],'saved gate set')
 for st in z['steps']:expect(st['returncode']==0 and sha(path.parent/(st['stage']+'.log'))==st['log_sha256'],'saved official log')
 return z
def compiled_valid(path,row):
 z=json.loads(path.read_text());src=ROOT/row['path'];obj=src.with_suffix('.olean')
 expect(z.get('status')=='COMPILER_SUCCESS' and z.get('returncode')==0 and z.get('module')==row['module'],'incomplete compiler attempt requires diagnosis')
 expect(z['source_sha256']==row['sha256']==sha(src)==sha(path.parent/'source.lean.snapshot'),'compiled source mismatch')
 expect(z['object_sha256']==sha(obj)==sha(path.parent/'module.olean'),'compiled object mismatch')
 expect(z['harness_sha256']==PIN['compile'] and z['virtual_memory_limit_bytes']==8*1024**3 and z['timeout_seconds']==1200,'compile limits/helper changed')
 expect(z['compiler_log_sha256']==sha(path.parent/'compiler.log'),'compile log changed')
 return z
ap=argparse.ArgumentParser();ap.add_argument('--max-new',type=int,default=210);a=ap.parse_args()
expect(0<=a.max_new<=210,'bounded part count')
lock=(OUT/'queue.lock').open('w');fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
rows=json.loads(M.read_text())['modules'][1:];expect(len(rows)==211,'part count')
rec={'schema':'p196-first19463-first-binding-queue-v2','manifest_sha256':PIN['manifest'],'runner_sha256':sha(Path(__file__)),'accepted_core_receipt_sha256':PIN['core_receipt'],'status':'RUNNING','started_unix':time.time(),'rows':[],'new_native_solver_calls':0,'new_RUP_checks':0,'old_import_compiles_or_replays':0,'max_new_parts':a.max_new}
env=os.environ.copy();env['LD_LIBRARY_PATH']='/tmp/p196_41ada_runtime_io_repair:'+str(H.T/'lib')+':'+str(H.T/'lib/lean')
new=0
try:
 for i,row in enumerate(rows):
  guards();src=ROOT/row['path'];expect(sha(src)==row['sha256'],'part source changed')
  short='FirstPattern19463Instances.Part'+str(i).zfill(3);group=('first19463_hosted_part000_pilot' if i==0 else 'first_pattern19463_part'+str(i).zfill(3)+'_verification')
  hist=D/'transport_kernel_verification'/short;stage=TMP/'transport_kernel_verification'/short
  mirror(stage,hist);mirror(hist,stage)
  item={'index':i,'module':row['module'],'source_sha256':row['sha256'],'saved_ids':row['saved_ids'],'status':'PENDING'};rec['rows'].append(item);save(rec)
  prior=sorted(hist.glob('attempt_*/receipt.json'))
  if prior:
   matches=[p for p in prior if json.loads(p.read_text()).get('status')=='PASS']
   expect(bool(matches),'prior incomplete official stage; diagnose without replay')
   q=matches[-1];z=official_valid(q,row)
   attempts=sorted((D/group).glob('attempt_*/receipt.json'));expect(bool(attempts),'missing compiled receipt')
   cp=attempts[-1];c=compiled_valid(cp,row)
   item.update(status='PASS_REUSED',compile_receipt=str(cp),compile_receipt_sha256=sha(cp),official_receipt=str(q),official_receipt_sha256=sha(q),object_sha256=c['object_sha256']);save(rec);continue
  if new>=a.max_new:
   item['status']='NOT_STARTED_BUDGET';rec['status']='PARTIAL_BUDGET';save(rec);break
  new+=1
  expect(os.statvfs(ROOT).f_bavail*os.statvfs(ROOT).f_frsize>=32*1024**2,'32MiB workspace reserve')
  attempts=sorted((D/group).glob('attempt_*/receipt.json'))
  if not attempts:
   expect(not src.with_suffix('.olean').exists(),'unreceipted object; inspect before compile')
   with (TMP/(short+'.compile.log')).open('w')as out:
    rc=subprocess.run([sys.executable,str(D/'run_local_new_module.py'),row['module'],'--group',group,'--seconds','1200','--stack-kib','262144'],env=env,stdout=out,stderr=subprocess.STDOUT).returncode
   expect(rc==0,'compile launcher failed')
   attempts=sorted((D/group).glob('attempt_*/receipt.json'));expect(bool(attempts),'compile receipt missing')
  cp=attempts[-1];c=compiled_valid(cp,row);guards()
  item.update(status='COMPILED',compile_receipt=str(cp),compile_receipt_sha256=sha(cp),object_sha256=c['object_sha256']);save(rec)
  H.TARGETS[short]=('FirstPattern19463Instances.Part'+str(i).zfill(3),['bindings_checked','local_claims'],row['sha256'],c['object_sha256'])
  oldargv=sys.argv;sys.argv=[str(D/'run_first_transport_replay.py'),short]
  try:
   H.D=TMP
   with (TMP/(short+'.replay_driver.log')).open('w')as out,contextlib.redirect_stdout(out):H.main()
  finally:sys.argv=oldargv;H.D=D;mirror(stage,hist)
  q=sorted(hist.glob('attempt_*/receipt.json'))[-1];z=official_valid(q,row);guards()
  item.update(status='PASS',official_receipt=str(q),official_receipt_sha256=sha(q),compiler_seconds=c['wall_seconds'],compiler_max_rss_kib=c['max_rss_kib'],replay_seconds=z['steps'][0]['seconds']);save(rec)
  print(json.dumps({k:item[k]for k in ['index','status','compiler_seconds','compiler_max_rss_kib','replay_seconds']}),flush=True)
 else:rec['status']='PASS'
 rec['completed']=sum(x['status']in ['PASS','PASS_REUSED']for x in rec['rows']);rec['new_parts']=new;rec['ended_unix']=time.time();save(rec)
except BaseException as e:
 rec['status']='STOPPED_FOR_DIAGNOSTIC';rec['error_type']=type(e).__name__;rec['error']=str(e);rec['ended_unix']=time.time();save(rec);raise
