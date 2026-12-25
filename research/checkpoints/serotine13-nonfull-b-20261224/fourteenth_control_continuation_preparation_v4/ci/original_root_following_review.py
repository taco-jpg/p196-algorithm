"""Independent data-only inspection of the genuine partial native run."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,re,zipfile
p=Path(__file__).resolve().parent
sha=lambda b:hashlib.sha256(b).hexdigest()
ex=json.loads((p/'extraction_receipt.json').read_text()); zip_path=p/'artifact17811897390.zip'
assert zip_path.stat().st_size==7474668
assert sha(zip_path.read_bytes())=='cdc6d5fe1e79779bccd1370a2f9c8b9ad7a86370b3a3b8ddfe9bc64dbc08fbdb'
checked=0
with zipfile.ZipFile(zip_path) as z:
 assert len(z.namelist())==len(ex['members'])==493
 assert {x['path'] for x in ex['members']}==set(z.namelist())
 for x in ex['members']:
  b=z.read(x['path']);assert len(b)==x['bytes'] and sha(b)==x['sha256'],x['path']
  if x['extracted']:
   assert (p/'evidence'/x['path']).read_bytes()==b;checked+=1
 raw=z.read('receipt.json');r=json.loads(raw)
 assert sha(raw)=='6291e1fe90526899afade41590cef86e427cbaa4733360341130ebbed2407b61'
 assert r['status']=='FAILED' and r['workflow_run']=='51693959393'
 assert r['workflow_commit']=='719b265f3b41366ca11309c28ad88d79f6f8683b'
 assert r['native_processes_started']==8 and not r['all_requested_module_gates_passed']
 assert [r[k] for k in ['dependency_count','accepted_research_dependency_count','accepted_phase_dependency_count','accepted_sharp_guard_dependency_count']]==[93,68,7,1]
 for k in ['dependency_proof_compilations','dependency_replays','accepted_phase_native_stages_repeated','accepted_research_native_stages_repeated','accepted_sharp_guard_native_stages_repeated']:
  assert r[k]==0,k
 pb=z.read('pins.json');pins=json.loads(pb)
 assert sha(pb)==r['pins_sha256']=='e97533478041e8fb7727f07d2db74c822da8fcaab098f9d1f00c1fb24f82eb7f'
 assert len(pins['modules'])==21 and sum(len(m['audited_endpoints']) for m in pins['modules'])==43
 for m in pins['modules']:
  for k in ['source','audit']:
   b=z.read('frozen_packet/'+m[k+'_file']);assert sha(b)==m[k+'_sha256'] and len(b)==m[k+'_bytes']
 assert len(r['modules'])==4 and len(r['steps'])==8
 stages=[]
 for i,s in enumerate(r['steps']):
  assert s['exit']==(1 if i==7 else 0) and not s['wall_timeout']
  assert s['limits']=={'address_space_bytes':8589934592,'cpu_seconds':1200,'kernel_processes':1,'wall_seconds':1200}
  b=z.read('logs/'+s['label']+'.log');assert sha(b)==s['log_sha256']
  if s['label'].endswith('_replay'):assert s['command'][0].endswith('/lean4checker')
  else:assert '-DwarningAsError=true' in s['command'] and '-j1' in s['command']
  stages.append({k:s[k] for k in ['label','exit','command','log_sha256','seconds']})
 tuples=[]
 for index,m in enumerate(r['modules'][:3]):
  pin=pins['modules'][index];assert pin['module']==m['module'] and pin['source_sha256']==m['source_sha256']
  object_path='candidate_objects/'+m['module'].replace('.','/')+'.olean';ob=z.read(object_path)
  oh=sha(ob);assert oh==m['object_sha256_after_audit'] and m['same_object']
  if index==0:
   assert m['status']=='PRIOR_COMPILE_REPLAY_WITH_FRESH_IMPORTED_AUDIT_PASSED'
   assert m['current_compile_processes']==m['current_replay_processes']==0
   prior=m['prior_native_stage_evidence'];assert prior['object_sha256']==oh==prior['restored_object_sha256']
   old=json.loads((p.parent/'nonfull_b_fourteenth_provenance_run51691883935/evidence/receipt.json').read_text())
   assert prior['original_successful_native_steps']==old['steps'][:2]
   assert prior['original_failed_imported_audit_step']==old['steps'][2]
   assert oh==old['modules'][0]['object_sha256_after_replay']
   assert m['current_native_stages']==1
  else:
   assert m['status']=='COMPILE_REPLAY_IMPORTED_AUDIT_PASSED'
   assert oh==m['object_sha256_before_replay']==m['object_sha256_after_replay']
   assert m['current_native_stages']==3
  aud=z.read('frozen_packet/'+pin['audit_file']).decode()
  assert len(re.findall(r'^example\b',aud,re.M))==len(pin['audited_endpoints'])
  assert len(re.findall(r'^#print axioms\s+',aud,re.M))==len(pin['audited_endpoints'])
  assert set(m['axioms'])==set(pin['audited_endpoints'])
  for ax in m['axioms'].values():assert set(ax)<={'propext','Classical.choice','Quot.sound'}
  tuples.append({'module':m['module'],'source_sha256':m['source_sha256'],'object_sha256':oh,'object_bytes':len(ob),'audit_sha256':pin['audit_sha256'],'endpoint_count':len(pin['audited_endpoints']),'status':m['status']})
 assert sum(t['endpoint_count'] for t in tuples)==8
 failed=r['modules'][3];assert failed['status']=='STARTING' and failed['source_sha256']=='9ef1019d603c52815e3b6c2e226a1ed04d276048a6c1c214d68837bff7861c47'
 assert 'failed to synthesize' in z.read('logs/'+r['steps'][-1]['label']+'.log').decode()
 rt=r['runtime_reuse']
 assert rt['compiler_sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
 assert rt['checker_sha256']=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
 assert not rt['runtime_rebuilt'] and not rt['checker_rebuilt']
out={'status':'GENUINE_THREE_MODULE_EIGHT_ENDPOINT_ACCEPTANCE_CONFIRMED','reviewed_at_utc':datetime.now(timezone.utc).isoformat(),'source_commit':r['workflow_commit'],'run':51693959393,'artifact':17811897390,'original_aggregate_status':'FAILED','zip_sha256':sha(zip_path.read_bytes()),'raw_receipt_sha256':sha(raw),'members_rehashed':493,'extracted_compared':checked,'frozen_sources':21,'frozen_endpoint_types':43,'accepted_modules':tuples,'accepted_endpoint_count':8,'current_passed_native_stages':7,'current_failed_native_stages':1,'prior_profiles_compile_replay_repeated':False,'stages':stages,'new_native_processes':0,'remaining_modules':18,'remaining_endpoints':35,'P196_verdict':'UNRESOLVED'}
f=p/'root_following_review.json';f.write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({'status':out['status'],'sha256':sha(f.read_bytes()),'members':493,'accepted_modules':3,'accepted_endpoints':8,'new_native':0}))
