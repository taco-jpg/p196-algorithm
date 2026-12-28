from pathlib import Path
from decimal import Decimal
import ast,copy,hashlib,json,os,stat,time
root=Path(__file__).resolve().parent;cfg=json.loads((root/'RETRY_CONFIG.json').read_text())
baseline=Path(cfg['baseline']);packet=Path(cfg['source_packet'])
assert not (root/'INPUT_BINDINGS.json').exists()
def pin(path):
 p=Path(path);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1048576),b''):s.update(b);g.update(b)
 return dict(bytes=n,sha256=s.hexdigest(),git_blob_sha1=g.hexdigest(),mode='100644')
def write(path,b):
 path.parent.mkdir(parents=True,exist_ok=True)
 with path.open('xb') as f:f.write(b)
def save(path,x):write(path,(json.dumps(x,indent=2)+'\n').encode())
start=time.monotonic_ns()
assert pin(baseline/'verify_three_stages.py')==cfg['baseline_runner']
assert pin(baseline/'INPUT_BINDINGS.json')==cfg['baseline_input_map']
assert pin(baseline/'PRIOR_ATTEMPT_HISTORY.json')==cfg['baseline_history']
assert pin(baseline/'LEAN_VERIFICATION.json')==cfg['first_native_report']
assert pin(root/'verify_three_stages.py')==cfg['runner'];ast.parse((root/'verify_three_stages.py').read_text())
old=json.loads((baseline/'INPUT_BINDINGS.json').read_text())
report=json.loads((baseline/'LEAN_VERIFICATION.json').read_text())
assert report['status']=='FAILED' and len(report['stages'])==1
stage=report['stages'][0]
assert stage['returncode']==1 and not stage['timed_out'] and stage['object'] is None
assert report['current_charge_seconds']==report['all_component_seconds']==cfg['prior_charge_seconds']
assert report['native_processes_started']==1
assert stage['input_postcheck']==dict(input_objects=66,standard_objects=1471,runtime_components=5,source_files=2,exact=True)
assert len(old['objects'])==66 and len(old['runtime_and_standard'])==1476
assert cfg['current_native_claim']['fence']==2 and cfg['current_source_claim']['fence']==3
objects=root/'objects';objects.mkdir();sources=root/'source';sources.mkdir();reference=root/'reference';reference.mkdir()
rows=[];links=[]
for item in old['objects']:
 original=Path(item['path']);relative=item['module'].replace('.','/')+'.olean';target=objects/relative
 assert stat.S_ISREG(original.stat().st_mode) and pin(original)==item['binding']
 assert original.stat().st_mode&0o777==item['permissions']
 target.parent.mkdir(parents=True,exist_ok=True);os.link(original,target)
 assert target.stat().st_dev==original.stat().st_dev and target.stat().st_ino==original.stat().st_ino
 current=copy.deepcopy(item);current['path']=str(target);rows.append(current)
 links.append(dict(module=item['module'],old_path=str(original),path=str(target),binding=item['binding'],permissions=item['permissions'],method='same_device_hardlink',same_inode=True))
assert len(rows)==66 and len({x['module'] for x in rows})==66
source_rows={}
for key,name in [('source',cfg['module']+'.lean'),('audit',cfg['module']+'Audit.lean')]:
 original=packet/name;target=sources/name
 assert pin(original)==cfg[key]
 write(target,original.read_bytes());target.chmod(0o444);assert pin(target)==cfg[key]
 source_rows[key]=dict(path=str(target),relative_path=name,binding=cfg[key],permissions=0o444)
for x in old['runtime_and_standard']:
 assert pin(x['path'])=={k:x[k] for k in ['bytes','sha256','git_blob_sha1','mode']}
 assert Path(x['path']).stat().st_mode&0o777==x['permissions']
imports=[x[7:].strip() for x in (sources/(cfg['module']+'.lean')).read_text().splitlines() if x.startswith('import ')]
assert imports==old['explicit_imports']==old['explicit_project_imports']==['NormalSixteenSixRowsAncestorTransition']
inputs=copy.deepcopy(old);inputs.update(module=cfg['module'],source_commit=cfg['source_commit'],source_readback=cfg['source_readback'],objects=rows,sources=source_rows)
inputs['search_path']['LEAN_PATH']=str(objects)+':'+old['search_path']['LEAN_PATH'].split(':')[1]
save(root/'INPUT_BINDINGS.json',inputs)
old_history=json.loads((baseline/'PRIOR_ATTEMPT_HISTORY.json').read_text())
history=dict(schema=1,scope='Single corrected induction-API retry of the same upper-nine ancestor-run theorem',
 prior_consumed_seconds=cfg['prior_charge_seconds'],cost_reset=False,prior_current_candidate_attempts=1,
 first_failure_commit=cfg['first_failure_commit'],first_failure_root=cfg['first_failure_root'],
 first_report=cfg['first_native_report'],first_source_commit=old['source_commit'],
 retained_first_attempt_history=old_history,accepted_parent_stages_rerun=0,
 task_recovery=dict(previous_fence=1,current_fence=2,source_fence=3,old_authority_and_error_retained=True))
save(root/'PRIOR_ATTEMPT_HISTORY.json',history)
authority=dict(schema=1,native_enabled=False,agent=468,fence=2,task=cfg['current_native_claim'],
 source_commit=cfg['source_commit'],source_readback=cfg['source_readback'],runner=cfg['runner'],runner_file='verify_three_stages.py',
 new_processes_allowed=3,one_attempt_only=True,stop_on_first_failure=True,root_review_complete=False,root_review_file=None,
 limits=cfg['limits'],prior_consumed_seconds=cfg['prior_charge_seconds'],accepted_parent_reruns_allowed=0,
 activation_blockers=['Exact current Root review and explicit retry authority are pending'],P196='UNDECIDED')
save(root/'PRELAUNCH_AUTHORITY.json',authority)
save(root/'PRELAUNCH_PUBLICATION.json',dict(schema=1,status='BLOCKED_PENDING_CURRENT_ROOT_RETRY_APPROVAL',
 commit=None,runner=pin(root/'verify_three_stages.py'),inputs=pin(root/'INPUT_BINDINGS.json'),authority=pin(root/'PRELAUNCH_AUTHORITY.json'),
 history=pin(root/'PRIOR_ATTEMPT_HISTORY.json'),native_enabled=False,new_object=None,new_stages=[]))
for dest,src in {
 'FIRST_VERIFY_THREE_STAGES.py':'verify_three_stages.py','FIRST_INPUT_BINDINGS.json':'INPUT_BINDINGS.json',
 'FIRST_PRIOR_ATTEMPT_HISTORY.json':'PRIOR_ATTEMPT_HISTORY.json','FIRST_LEAN_VERIFICATION.json':'LEAN_VERIFICATION.json',
 'FIRST_COMPILE.log':'01_compile.log','FIRST_RESOURCE.json':'01_compile.resource.json',
 'FIRST_PRELAUNCH_AUTHORITY.json':'PRELAUNCH_AUTHORITY.json','FIRST_ACTIVATION_CONSUMED.json':'ACTIVATION_CONSUMED.json'}.items():
 write(reference/dest,(baseline/src).read_bytes())
for dest,src in [('SOURCE_REPAIR_SCOPE.json','REPAIR_SCOPE.json'),('EXACT_SOURCE_DELTA.json','EXACT_SOURCE_DELTA.json'),('SOURCE_PUBLIC_INTERFACES.json','PUBLIC_INTERFACES.json')]:
 write(reference/dest,(packet/src).read_bytes())
for name in ['SOURCE_READBACK.json','FINAL_HANDOFF.json']:
 write(reference/('SOURCE_'+name),(packet.parent/'readback'/name).read_bytes())
save(root/'EXACT_INPUT_DELTA.json',dict(schema=1,baseline=cfg['baseline_input_map'],current=pin(root/'INPUT_BINDINGS.json'),
 all66_rows_unchanged_except_absolute_overlay_path=True,all1476_runtime_rows_identical=True,
 source=cfg['source'],audit=cfg['audit'],direct_imports_unchanged=True,current_claim_fence=2,source_claim_fence=3))
save(root/'ZERO_CURRENT_NATIVE_LEDGER.json',dict(schema=1,current_native_processes_started=0,current_object=None,current_stages=[],
 previous_native_processes=1,previous_returncode=1,previous_charge_seconds=cfg['prior_charge_seconds'],
 provider_calls=0,accepted_parent_reruns=0,canonical_pool_admission=False,P196='UNDECIDED'))
save(root/'PHYSICAL_INPUT_READBACK.json',dict(schema=1,status='PASS_EXACT66_HARDLINKS_1471_STANDARD_5_RUNTIME_CORRECTED_SOURCE_NO_NATIVE',
 input_map=pin(root/'INPUT_BINDINGS.json'),objects=links,object_count=66,standard_count=1471,runtime_count=5,
 all1476_fingerprints_and_permissions_verified=True,source=cfg['source'],audit=cfg['audit'],
 cpu2_available=2 in os.sched_getaffinity(0),affinity=sorted(os.sched_getaffinity(0)),
 prior_object_permissions_unchanged=True,elapsed_ns=time.monotonic_ns()-start,current_native_processes_started=0))
print(json.dumps(dict(status='PASS_DISABLED_RETRY_MATERIALIZATION',input_map=pin(root/'INPUT_BINDINGS.json'),
 physical=pin(root/'PHYSICAL_INPUT_READBACK.json'),source=cfg['source'],audit=cfg['audit'],objects=66,standard=1471,runtime=5,current_native=0),indent=2))
