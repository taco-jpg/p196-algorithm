"""Preserve v19 and new actual evidence; never replay a proof or native query."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib,json,zipfile
R=Path('/workspace/scratch/41adaf5a294f');P=R/'root_profile_quotient_encoder'
D=R/'inactive_profile_constructor/derivative';C=R/'collector_reverse_correspondence';RC=R/'reverse_profile_collectors'
OLD=P/'durable/v19/P196_IncomingProfile_Normalization_Progress.zip'
OLD_SHA='0f99f49f48e63934cb0881f2306ae3d5e2b0e4429a30265a907dc442eefd8fb6'
def sha(b):return hashlib.sha256(b).hexdigest()
def read(p):return json.loads(p.read_bytes())
def enc(x):return (json.dumps(x,indent=2)+'\n').encode()
def ref(p,h=None):
 b=p.read_bytes();got=sha(b)
 if h:assert got==h,str(p)
 return {'path':str(p.relative_to(R)),'bytes':len(b),'sha256':got}
def main():
 old=OLD.read_bytes();assert len(old)==60236804 and sha(old)==OLD_SHA
 with zipfile.ZipFile(OLD) as z:
  assert len(z.namelist())==len(set(z.namelist()))
  payload={n:z.read(n) for n in z.namelist() if n!='MANIFEST.json'};pm=z.read('MANIFEST.json')
 previous=dict(payload);assert len(previous)==5031
 payload['history/v19_CURRENT_CHECKPOINT.json']=payload['CURRENT_CHECKPOINT.json'];payload['history/v19_MANIFEST.json']=pm
 cp=json.loads(payload['CURRENT_CHECKPOINT.json'])
 assert cp['p196_status']=='UNRESOLVED' and cp['complete_saved_refutation']=='UNPROVED'
 cp.update(schema='p196-actual196-root41ada-continuation-v20',previous_checkpoint_version=19,recorded_utc=datetime.now(timezone.utc).isoformat())
 tp=D/'terminal_result/original_terminal_readback.json';tr=read(tp)
 assert tr['status']=='PASS_ORIGINAL_ARTIFACT_AND_COMPLETE_QUERY_RECORDS' and tr['classification']=='UNKNOWN_NO_VALIDATED_CANDIDATE'
 assert tr['run_id']==51716457918 and tr['original_member_count']==258 and tr['outcome']=='UNKNOWN'
 cp['inactive_profile_constructor_run'].update(status='COMPLETED_UNKNOWN_SOLE_ORIGINAL_INTAKE_PASS',result='UNKNOWN',candidate=None,
  terminal_intake_status='FULL_PASS_ONCE_258_MEMBERS_AND_COMPLETE_QUERY',
  terminal_intake=ref(tp,'7255d14db5ce41a4395ef47a16e0dd9566e10925edbdf4823461faed608634fb'),
  result_commit='6d45f5632b63da5b23c742340c41149969bc393e',result_publication=ref(D/'terminal_result_publication_readback.json'),
  terminal_reader_sha256='4d059717c13906f84cb5e85c8c72c4a4b4456b12fb65d142081ac90e06551460',
  query=tr['query'],actual_run=tr['run'],artifact_id=17822347630,original_artifact_bytes=119384936,
  original_artifact_sha256='737bc17623a363d69530152ca57c7293dc9910c63b872ffb4e5e36bf9abd5f05',
  original_library_file_id='libfile_15ff0bac49c4819180ab1105c229d137',original_library_version=0,
  original_library_receipt=ref(D/'native_original_library_receipt.json'),full_query_scans=1,
  original_intake_repetition_forbidden=True,native_query_repetition_forbidden=True)
 cp['inactive_profile_guard_constructor'].update(status='DISTINCT36_PROFILE_COMPLETED_UNKNOWN',new_constructor_execution_status='COMPLETED_UNKNOWN_RUN51716457918_NO_REPEAT',actual_query_clauses=24990243,actual_query_variables=638502)
 s83=R/'post_v13_defect_delta/saved20283_20288_binding/accepted_result_readback.json';a83=read(s83)
 assert a83['status']=='PASS_EXACT_ACCEPTED_RESULT_PUBLICATION' and a83['commit']=='96e52b06bd55f253fdda7e527ecf751d714beb87'
 cp['saved20283_20288_continuation'].update(status='FULL_PASS_STRICT_COMPILE_SAME_OBJECT_REPLAY_31_EXACT_AUDITS',accepted_at_snapshot=True,
  result_commit=a83['commit'],original_run_id=51717717969,publication=ref(s83),
  actual_primary_sha256='d4023b96f540d5ead9661cf491cc55c15f07f9c6204197ef297fa47ca07e107e',
  sole_original_intake_sha256='328d0343a106923f70afbaac7885e148bf62ac71d37792bb2f9836b717553348',
  observed_axioms=['propext','Quot.sound'],original_library_file_id='libfile_c04649c5c99081919f517bb3219653d5',original_library_version=0,proof_repetition_forbidden=True,intake_repetition_forbidden=True)
 rev={'status':'STRICT_COMPILE_PASS_FIRST_OFFICIAL_GATE_PENDING','module':'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCollectorReverse',
  'source_commit':'c14a9bd56cf644725d5e1111128a1954805b9fd9','source_sha256':'1b820d4a810bfbe939b41f72a18b2f6efc5713ce88b243731efc14070a0fd06c',
  'object_sha256':'053a8804cab5cf9a8d3e3ecc11ead5ebb68b18f62778979a02f77dbc4cff3137','new_modules':1,'new_endpoints':4,'accepted_dependencies':77,'total_closure':78,
  'compile_receipt':ref(C/'compile_history/ProfileCollectorReverse/attempt_0002/receipt.json','c19a1c8000ce0080de8d78cc771b62b563b673b96f572417715d31a8cc6a9a0e'),
  'compiled_commit':'0ec25d25388989ee2da5048acf2c02b13d8f793a','compiled_library_file_id':'libfile_7c893302c2788191a0abe2b81f7f403f','compiled_library_version':0,
  'compile_attempt_0001':'UNKNOWN_AFTER_EXECUTOR_LOSS_NO_VERDICT_OR_OBJECT_RECOVERED','new_compilation_forbidden':True,
  'official_plan':ref(C/'official_gate/plan.json','874131bb1c7a5c714cbd9810fb96f32afa987630a94cc46ae01a2289eab6939d'),
  'root_review':ref(C/'official_gate/independent_replay_review.json','79fa3bb21e4fc4e554b96bb7211235b2fdd8e582b93eb4f5570280f57b5d5e9f'),'full_numeric_cnf_equivalence_claimed':False}
 ivp=C/'official_gate/invocations/ProfileCollectorReverse.json'
 if ivp.is_file():
  iv=read(ivp);assert iv['status']=='PASS' and iv['official_replays']==1 and iv['fresh_endpoint_audits']==4 and iv['protected_before']==iv['protected_after']
  rev.update(status='FIRST_OFFICIAL_REPLAY_FOUR_AUDITS_PASS_PRIMARY_PENDING',official_invocation=ref(ivp),official_repetition_forbidden=True)
 pp=C/'verification.json'
 if pp.is_file():
  pr=read(pp);assert pr['status']=='PASS' and pr['module_count']==pr['fresh_kernel_replays']==1 and pr['fresh_endpoint_audits']==4 and pr['incomplete_modules']==0
  assert pr['modules'][0]['object_sha256']==rev['object_sha256']
  rev.update(status='FULL_PASS_NEW1_MODULE_4_ENDPOINTS',actual_primary=ref(pp))
 cp['reverse_profile_collector_formalization']=rev
 cp['reverse_profile_collector_constructor']={'status':'REVIEWED_SOURCE_CONTROLS_UNEXECUTED','owner':'root','source_commit':'fc804dadad1c5e78f912bff34993f59b58555675',
  'publication':ref(RC/'source_publication_readback.json'),'adapter':ref(RC/'reverse_profile_collector_adapter.py','5587a92235dea54683086df0dfad1d9a1e6a832888bca68393a13baff113f50b'),
  'controls_source':ref(RC/'run_reverse_collector_controls.py','112094a30b3c927d9788d920ed8fa997af68dd174b09734a6563b7d5a20e7c40'),
  'adapter_review':ref(RC/'adapter_independent_review.json'),'control_source_review':ref(RC/'control_source_independent_review.json'),
  'clauses_at36':90720,'literals_at36':524880,'new_variables':0,'all_ordered_state_pairs':True,'singleton_aliases_preserved':True,
  'initial_typed_key_source_defect_preserved':True,'controls_require_actual_new_primary_and_final_plan_review':True,'new_native_query_dispatched':False}
 crp=RC/'control_execution/attempt_0001/result.json'
 if crp.is_file():
  cr=read(crp);assert cr['status']=='PASS_NEW_REVERSE_PROFILE_COLLECTOR_CONTROLS'
  cp['reverse_profile_collector_constructor'].update(status='NEW_CONTROLS_FULL_PASS_INTEGRATION_PENDING',actual_controls=ref(crp),control_repetition_forbidden=True)
 cp['saved20289_continuation']={'owner':'lean_environment','actions':[20289],'learned_indices':[826],'new_modules':2,'endpoints':6,
  'source_commit':'e51fb6a2421681f59996c78202e5e902e05b178a','run_id':51720616415,'run_source_commit':'de5c720724eda182189812feafbfc54d20578a35',
  'status':'WORKFLOW_SUCCESS_ORIGINAL_INTAKE_PENDING','original_library_file_id':'libfile_c5875728d0bc819181e8edfa0acfd728','original_library_version':0,'redispatch_forbidden':True,'full_saved22':'UNPROVED'}
 s89=R/'post_v13_environment_delta/saved20289_binding/accepted_result_readback.json'
 if s89.is_file():
  r89=read(s89);assert 'PASS' in r89['status'];cp['saved20289_continuation'].update(status='ACCEPTED_RESULT_PUBLISHED',publication=ref(s89))
 cp['saved20290_continuation']={'owner':'defect_research','actions':[20290],'learned_indices':[827],'new_modules':2,'endpoints':6,'status':'SOURCE_ONLY_NO_ACCEPTED_PROOF_AT_SNAPSHOT','source_commit':'d374839eb0af9711252a77db0c918b5c19de6db1','reviewer':'lean_environment','full_saved22':'UNPROVED'}
 cp['runtime_reset_recovery_v19']=ref(P/'durable/v19/recovery_after_runtime_reset.json')
 cp['post_native_owned_coordination']=ref(D/'completed_native_coordination_readback.json')
 cp['continuation_requirements']=[
  'P196 UNRESOLVED; accepted original-DFA lower bound21; full saved Native22 UNPROVED.',
  '36_profile51716457918 completed UNKNOWN; original258-member/full-query intake7255d14d PASS once; result6d45f563 and originalLibrary15ff0bac. NEVER repeat query or intake.',
  'All prior accepted proofs, bindings, controls and native queries remain completed. Preserve original bytes and failure histories.',
  'Reverse1/4 source1b820d4a/object053a compiled in recovery attempt2. Attempt1 remains UNKNOWN after executor loss. Use actual primary/official receipt here; no recompile or accepted replay.',
  'Root owns reverse numeric adapter5587 and controls1120. Actual primary plus final plan review required before sole new controls. Defect owns separate reverse native metadata binding. No new native dispatch at this snapshot.',
  '20283–20288 FULL2/31 accepted96e52b06. Environment owns20289 run51720616415/original intake; Defect owns20290 source2/6d374839e. Read latest receipts before continuing.',
  'All5031 v19 payloads preserved byte-exact. External tmp reset required only exact archive restoration, no completed work repetition.',
  'Organizer owns main. Preserve other owners and every task setting; update only owned comment/block.']
 cp['durable_progress']={'library_file_id':'libfile_5bef816b104081918c675e70147926c8','version':19,'bytes':60236804,'sha256':OLD_SHA,'scope':'Previous completed archive; v20 has separate outer receipt.'}
 changed={};seen=set()
 def add(p):
  if p in seen:return
  seen.add(p)
  if not p.is_file() or p.is_symlink() or '__pycache__' in p.parts or '.private.' in p.name or p.name.endswith('.tool.json'):return
  if p.suffix=='.zip' or p.name.endswith('.tmp') or p.stat().st_size>16*1024**2:return
  b=p.read_bytes();name=str(p.relative_to(R))
  if name in payload:
   if payload[name]==b:return
   dest='history/v19_payloads/'+name;assert dest not in payload;payload[dest]=payload[name];changed[name]=dest
  payload[name]=b
 for folder in [R/'inactive_profile_constructor',R/'inactive_tail_concrete_witness',RC,C,R/'post_v13_environment_delta',R/'post_v13_defect_delta',P/'durable/v19']:
  assert folder.is_dir(),str(folder)
  for p in sorted(folder.rglob('*')):add(p)
 add(Path(__file__))
 cache=P/'durable/completed_checkpoint_cache_release_v16_v18.json'
 if cache.is_file():add(cache)
 payload['CURRENT_CHECKPOINT.json']=enc(cp)
 for name,b in previous.items():assert payload['history/v19_CURRENT_CHECKPOINT.json' if name=='CURRENT_CHECKPOINT.json' else changed.get(name,name)]==b,name
 manifest={'schema':'p196-preserved-incoming-profile-progress-v20','previous_version':19,'previous_archive_sha256':OLD_SHA,'preserved_previous_payloads':len(previous),'updated_paths_preserved':changed,'files':[{'path':n,'bytes':len(b),'sha256':sha(b)} for n,b in sorted(payload.items())]}
 od=Path('/tmp/p196_root_progress_v20_41ada');od.mkdir(exist_ok=False);out=od/'P196_IncomingProfile_Normalization_Progress.zip'
 with zipfile.ZipFile(out,'x',zipfile.ZIP_DEFLATED,compresslevel=9) as z:
  for n,b in sorted(payload.items()):z.writestr(n,b)
  z.writestr('MANIFEST.json',enc(manifest))
 with zipfile.ZipFile(out) as z:
  assert len(z.namelist())==len(set(z.namelist()))==len(payload)+1 and z.testzip() is None
  for n,b in payload.items():assert z.read(n)==b,n
 local=P/'durable/v20';local.mkdir(parents=True,exist_ok=False);link=local/out.name;link.symlink_to(out)
 (P/'current_checkpoint_v20.json').write_bytes(payload['CURRENT_CHECKPOINT.json'])
 report={'path':str(out),'workspace_path':str(link),'bytes':out.stat().st_size,'sha256':sha(out.read_bytes()),'payloads':len(payload),'previous_version':19,'previous_archive_sha256':OLD_SHA,'preserved_previous_payloads':len(previous),'all_previous_bytes_preserved':True,'all_payload_bytes_read_back':True,'crc_pass':True,'native_run_id':51716457918,'native_result_at_snapshot':'UNKNOWN','reverse_formalization_status':rev['status'],'p196_status':'UNRESOLVED','complete_saved_refutation':'UNPROVED'}
 (local/'archive_readback.json').write_bytes(enc(report));print(json.dumps(report))
if __name__=='__main__':main()
