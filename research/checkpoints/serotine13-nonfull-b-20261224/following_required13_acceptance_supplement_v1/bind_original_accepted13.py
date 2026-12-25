from pathlib import Path
from datetime import datetime,timezone
import hashlib,json
R=Path('/workspace/scratch/4b38b451f007');D=R/'p196_from100_following_source_supplement';E=R/'nonfull_b_thirteenth_canonical_run51687877016'
sha=lambda b:hashlib.sha256(b).hexdigest()
def record(p):
 b=p.read_bytes();return {'path':str(p),'bytes':len(b),'sha256':sha(b)}
sp=D/'source_supplement.json';prior=sp.read_bytes();assert sha(prior)=='46dffd8f7dad68e55225d52ff7b5fb4e3561c7f9737d9a4d2b34a395e8b3838f'
(D/'source_supplement.before_acceptance51687877016.json').write_bytes(prior);out=json.loads(prior)
ip=R/'p196_fourteenth_filter_inventory_v2/source_dependency_inventory.json';ib=ip.read_bytes();assert sha(ib)=='88c6c567d1d17269b1791b01a63765ffafb9c74153f78533532639a1f2c11ae9'
inv=json.loads(ib);oldrows=inv['selected_by_original_evidence_family']['pending_current13']
tp=E/'accepted_tuples.json';tb=tp.read_bytes();assert sha(tb)=='2fd6757adf6b7fcf84c8cdcf6818a9ea11fe1b93cd8de8a3cec07393739025bb'
tuples=json.loads(tb);pin=tuples['artifact_pin'];assert pin['run_id']==51687877016
rp=E/'evidence/receipt.json';rb=rp.read_bytes();assert sha(rb)==pin['receipt_sha256'];raw=json.loads(rb)
assert raw['status']==pin['aggregate_status'] and raw['workflow_commit']==pin['source_commit']
assert raw['all_requested_module_gates_passed'] and raw['native_processes_started']==36
accepted={r['module']:r for r in tuples['modules']};actual={r['module']:r for r in raw['modules']};steps={r['label']:r for r in raw['steps']}
selected=[];checks=[]
for frozen in oldrows:
 m=frozen['module'];a=accepted[m];rr=actual[m]
 assert a['source_sha256']==frozen['source_sha256']==rr['source_sha256'],m
 assert a['audit_sha256']==frozen['audit_sha256'],m
 assert a['module_status']==rr['status']=='COMPILE_REPLAY_IMPORTED_AUDIT_PASSED'
 assert rr['same_object'] and all(rr[k]==a['object_sha256'] for k in ['object_sha256_before_replay','object_sha256_after_replay','object_sha256_after_audit'])
 files=[]
 for kind in ['source','object','audit']:
  p=E/'evidence'/a[kind+'_file_in_artifact'];b=p.read_bytes()
  assert len(b)==a[kind+'_bytes'] and sha(b)==a[kind+'_sha256'],str(p)
  files.append(record(p))
 assert len(a['original_steps'])==3 and a['current_native_stages']==0
 logs=[]
 for stage in a['original_steps']:
  assert stage==steps[stage['label']]
  assert stage['status']=='PASSED' and stage['exit']==0 and not stage['wall_timeout']
  p=E/'evidence/logs'/(stage['label']+'.log');assert sha(p.read_bytes())==stage['log_sha256'];logs.append(record(p))
 assert set(a['axioms'])==set(a['audited_endpoints'])
 assert all(set(ax)<=set(['propext','Classical.choice','Quot.sound']) for ax in a['axioms'].values())
 selected.append(a)
 checks.append({'module':m,'frozen_source_and_full_audit_match':True,'original_same_object_identity_match':True,'actual_original_files':files,'actual_original_logs':logs})
assert len(selected)==7
out['status']='DISTINCT_SOURCE_SUPPLEMENT_REQUIRED13_IMPORTS_NOW_ACCEPTED_GATE_UNFROZEN'
out['updated_at_utc']=datetime.now(timezone.utc).isoformat()
out['prior_supplement_sha256']=sha(prior)
out['required_current13_modules_now_accepted']=out['required_current_pending13_modules']
out['required_current_pending13_modules']=[]
out['accepted_required13_inputs']={'permanent_acceptance_commit':'240955fc8ea8bfb34f6e5d9c3ed514f440b2516e','artifact_pin':pin,
 'original_accepted_tuples':record(tp),'original_raw_receipt':record(rp),
 'root_original_acceptance_review':record(E/'root_original_acceptance_review.json'),
 'modules':selected,'read_only_binding_checks':checks,
 'scope':'Exactly the seven imports required by the frozen21 source closure, selected from the twelve genuinely accepted original modules.'}
out['acceptance_boundary']='All seven formerly pending13 imports now have actual original compile/replay/full-type-audit success at run51687877016. New following proof sources remain pending; no old native stage was repeated.'
out['original21_inventory_still_byte_identical']=sha(ip.read_bytes())==sha(ib)
assert out['original21_inventory_still_byte_identical']
sp.write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'status':out['status'],'supplement':record(sp),'required_newly_accepted_modules':7,'original_stages_bound':21,'remaining_current13_pending':0,'new_native_processes':0,'frozen21_sha256':sha(ip.read_bytes())},indent=2))
