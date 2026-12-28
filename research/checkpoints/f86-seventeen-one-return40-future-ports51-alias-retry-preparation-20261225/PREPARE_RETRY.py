from pathlib import Path
from decimal import Decimal
import errno, hashlib, json, os, shutil
root=Path(__file__).resolve().parent
plan=json.loads((root/'MATERIALIZATION_PLAN.json').read_text())
packet=root/'packet'
def pin(p):
 p=Path(p); n=p.stat().st_size; s=hashlib.sha256(); g=hashlib.sha1(b'blob '+str(n).encode()+bytes([0]))
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1048576),b''):s.update(b);g.update(b)
 return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
def put_json(p,v):p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(v,indent=2,ensure_ascii=False)+chr(10))
assert not (root/'PREPARATION_DATA.json').exists()
records=[]
for row in plan['files']:
 dst=packet/row['path'];dst.parent.mkdir(parents=True,exist_ok=True)
 if row['reuse_path']:
  src=Path(row['reuse_path']);assert pin(src)==row['binding'],str(src)
  if not dst.exists():
   try:os.link(src,dst)
   except OSError as e:
    if e.errno!=errno.EXDEV:raise
    shutil.copyfile(src,dst)
 assert pin(dst)==row['binding'],str(dst)
 records.append({'kind':'complete_packet_body','path':row['path'],'pass':True,'binding':row['binding'],'reused_path':row['reuse_path']})
for name in ['verify_six_stages.py','INPUT_BINDINGS.json','PRIOR_ATTEMPT_HISTORY.json','DISABLED_AUTHORITY.json']:
 dst=root/name;assert not dst.exists();os.link(packet/name,dst)
inputs=json.loads((root/'INPUT_BINDINGS.json').read_text())
old=json.loads(Path(plan['old_input']).read_text())
assert len(inputs['objects'])==99 and len(inputs['runtime_and_standard'])==1476 and len(inputs['sources'])==4
restored=[]
for current,previous in zip(inputs['objects'],old['objects']):
 a={k:v for k,v in current.items() if k!='path'};b={k:v for k,v in previous.items() if k!='path'}
 assert a==b,'non-path object change'
 src=Path(previous['path']);dst=Path(current['path']);dst.parent.mkdir(parents=True,exist_ok=True)
 assert pin(src)==previous['binding'] and src.stat().st_mode&0o777==previous['permissions']
 assert not dst.exists()
 try:os.link(src,dst);method='hardlink'
 except OSError as e:
  if e.errno!=errno.EXDEV:raise
  shutil.copyfile(src,dst);os.chmod(dst,previous['permissions']);method='EXDEV_exact_copy'
 assert pin(dst)==current['binding'] and dst.stat().st_mode&0o777==current['permissions']
 restored.append({'module':current['module'],'source':str(src),'path':str(dst),'binding':current['binding'],'permissions':current['permissions'],'method':method})
 records.append({'kind':'physical_object','module':current['module'],'pass':True})
assert inputs['runtime_and_standard']==old['runtime_and_standard']
for x in inputs['runtime_and_standard']:
 assert pin(x['path'])=={k:x[k] for k in ['bytes','sha256','git_blob_sha1','mode']}
 assert Path(x['path']).stat().st_mode&0o777==x['permissions']
records.append({'kind':'exact_runtime_map','objects':1476,'pass':True})
for key,x in inputs['sources'].items():
 dst=Path(x['path']);dst.parent.mkdir(parents=True,exist_ok=True);assert not dst.exists()
 shutil.copyfile(packet/'source'/x['relative_path'],dst);os.chmod(dst,x['permissions'])
 assert pin(dst)==x['binding'] and dst.stat().st_mode&0o777==x['permissions']
 records.append({'kind':'source_file','key':key,'binding':x['binding'],'pass':True})
delta=json.loads((packet/'RUNNER_DELTA.json').read_text())
before=(packet/delta['before_file']).read_text();after=(root/'verify_six_stages.py').read_text()
test=before
for x in delta['groups']:assert test.count(x['before'])==1;test=test.replace(x['before'],x['after'])
assert test==after
for x in reversed(delta['groups']):assert test.count(x['after'])==1;test=test.replace(x['after'],x['before'])
assert test==before
records.append({'kind':'exact_two_runner_inverse_groups','pass':True})
history=json.loads((root/'PRIOR_ATTEMPT_HISTORY.json').read_text())
closed=json.loads((packet/'history/first_future_failure/LEAN_VERIFICATION.json').read_text())
assert Decimal(history['previous_consumed_seconds'])+Decimal(history['new_closed_attempt']['charge_seconds'])==Decimal(history['prior_consumed_seconds'])==Decimal('921.7419381429926')
assert closed['all_column50_seconds']==history['prior_consumed_seconds'] and closed['generated_objects']=={} and len(closed['stages'])==1
assert closed['stages'][0]['returncode']==1
records.append({'kind':'closed_failure_cost_and_no_object','pass':True})
assert 3 in os.sched_getaffinity(0)
for n in ['PRELAUNCH_AUTHORITY.json','PRELAUNCH_PUBLICATION.json','ACTIVATION_CONSUMED.json','LEAN_VERIFICATION.json']:assert not (root/n).exists(),n
for n in ['NineZeroLowFutureTransition','SeventeenOneU26OneReturn40FuturePorts51']:assert not (root/'objects'/(n+'.olean')).exists(),n
records.append({'kind':'disabled_fresh_targets','pass':True})
put_json(root/'OBJECT_RESTORATION.json',{'schema':1,'status':'PASS_99_EXACT_RESTORED_INPUTS','rows':restored,'receipt_origins':sum(len(x['receipt_origins']) for x in inputs['objects']),'native_executions':0,'accepted_supplier_replays':0})
put_json(root/'PREPARATION_DATA.json',{'schema':1,'status':'PASS_DISABLED_RETRY_PREPARATION_DATA','records':records,'passed':len(records),'failed':0,'physical_objects':99,'runtime_and_standard':1476,'sources':4,'current_runner_groups':2,'prior_consumed_seconds':history['prior_consumed_seconds'],'new_native_processes':0,'accepted_supplier_replays':0,'historical_suites_executed':0})
print(json.dumps({'status':'PASS_DISABLED_RETRY_PREPARATION_DATA','passed':len(records),'objects':99,'runtime':1476,'sources':4,'native':0}))
