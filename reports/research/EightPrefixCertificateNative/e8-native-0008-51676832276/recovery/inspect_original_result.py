from pathlib import Path
import hashlib, json, statistics, sys
R=Path('/workspace/library-files/.scratch-e8e69f9d0f3e-native/recovery/hosted_native8_51676832276')
E=json.loads((R/'RECOVERY_EXPECTATIONS.json').read_bytes())
O=R/'original_output'; G=O/'history'/E['expected_native_run_id']
artifact_id=int(sys.argv[1])
outer=json.loads((R/f'ORIGINAL_FILES_{artifact_id}.json').read_bytes())
index={f['path']:f for f in outer['files']}
def pin(p):
 h=hashlib.sha256();size=0
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1024*1024),b''):h.update(b);size+=len(b)
 return {'bytes':size,'sha256':h.hexdigest()}
def read(p):return json.loads(p.read_bytes())
M=read(G/'execution.json'); F=read(G/'artifact_files.json')
mp=pin(G/'execution.json'); fp=pin(G/'artifact_files.json')
prefix='history/'+E['expected_native_run_id']+'/'
for path,h in F.items():
 assert index[prefix+path]['sha256']==h,('gate_manifest',path)
assert M['source_commit']==E['source_commit'] and M['source_tree']==E['source_tree']
assert M['source_plan_sha256']==E['source_plan_sha256']
assert M['native_run_id']==E['expected_native_run_id']
assert M['reused_source_object_pairs']==E['accepted_input']['pairs']
assert M['input_source_plan_sha256']==E['accepted_input']['source_plan_sha256']
assert M['input_intake_receipt_sha256']==E['accepted_input']['intake_receipt_sha256']
assert M['compiler_sha256']==E['runtime']['compiler_sha256']
assert M['checker_sha256']==E['runtime']['checker_sha256']
assert M['checker_commit']==E['runtime']['checker_commit']
assert not M['existing_pairs_compilation'] and not M['existing_pairs_replay']
assert not M['graph_query_invoked'] and not M['normalization_export_invoked']
order=E['target_order']; completed=M['completed_targets']
assert completed==order[:len(completed)]
assert set(M['targets'])<=set(order)
assert pin(O/'native_context.json')['sha256']==M['native_context_sha256']
base=Path(M['native_history_root'])/M['native_run_id']
def actual(path):
 rel=Path(path).relative_to(base).as_posix()
 assert rel in F and (G/rel).is_file() and not (G/rel).is_symlink()
 return rel,G/rel
rows=[];times={k:[] for k in ['build','replay','endpoint_audit']}
for i,n in enumerate(order):
 p=G/f'target-{i}.json'
 if not p.exists():
  rows.append({'index':i,'module':n,'status':'NO_TARGET_RECEIPT','accepted':False});continue
 t=read(p); tp=pin(p); exp=E['modules'][n]
 assert tp['sha256']==F[p.name] and t==M['targets'][n]
 assert t['module']==n and t['source_sha256']==exp['sha256'] and t['endpoints']==exp['endpoints']
 sr,sp=actual(t['source'])
 assert F[sr]==exp['sha256'] and index[prefix+sr]['bytes']==exp['bytes']
 accepted=n in completed
 row={'index':i,'module':n,'status':t['status'],'stage':t['stage'],'accepted':accepted,
      'source_sha256':t['source_sha256'],'receipt_sha256':tp['sha256'],'endpoints':t['endpoints'],'stages':{}}
 if accepted:
  assert t['status']=='passed' and t['stage']=='complete'
  assert t['completed_predecessors']==completed[:i]
  assert t['predecessor_objects']=={x:M['targets'][x]['object_sha256'] for x in completed[:i]}
  for k in ['source_unchanged','object_unchanged','object_unchanged_after_replay','strict_object_and_replayed_object_identical']:assert t[k] is True
  ro,op=actual(t['object'])
  assert F[ro]==t['object_sha256']
  row['object_sha256']=t['object_sha256'];row['axioms']=t['axioms']
  assert set(t['axioms'])==set(exp['endpoints'])
  assert all(set(a)<={'propext','Classical.choice','Quot.sound'} for a in t['axioms'].values())
 for k in times:
  if k not in t:continue
  st=t[k];rl,lp=actual(st['log'])
  assert F[rl]==st['log_sha256']
  assert read(G/(st['name']+'.json'))==st
  assert st['cpu_limit_seconds']==1200 and st['wall_limit_seconds']==1210
  assert st['address_space_limit_bytes']==8589934592 and len(st['cpu_affinity'])==1 and st['LEAN_NUM_THREADS']=='1'
  assert st['LEAN_PATH']==str(base/'payload/lib')
  row['stages'][k]={key:st[key] for key in ['exit_code','status','seconds','wall_timeout','log_sha256']}
  if accepted:
   assert st['exit_code']==0 and st['status']=='passed' and not st['wall_timeout']
   times[k].append(st['seconds'])
 if accepted:assert set(row['stages'])==set(times)
 rows.append(row)
T=read(O/'result_packet/transport_artifact.json'); P=read(O/'result_packet/PACKER_RECEIPT.json')
assert T['execution_sha256']==mp['sha256'] and T['gate_manifest_sha256']==fp['sha256']
assert T['gate_manifest_entries']==len(F) and T['accepted_target_order']==completed
assert T['baseline_pair_count']==E['accepted_input']['pairs']
assert T['accepted_pair_count']==E['accepted_input']['pairs']+len(completed)
assert T['baseline_intake_receipt_sha256']==E['accepted_input']['intake_receipt_sha256']
assert T['baseline_modules_sha256']==E['accepted_input']['modules_sha256']
assert T['baseline_source_plan_sha256']==E['accepted_input']['source_plan_sha256']
assert T['source_plan_sha256']==E['source_plan_sha256'] and T['source_commit']==E['source_commit'] and T['source_tree']==E['source_tree']
assert T['master_status']==M['status'] and T['native_run_id']==M['native_run_id']
zi=index['result_packet/native_result.zip']; assert zi['sha256']==T['sha256'] and zi['bytes']==T['bytes']
assert P['expected_execution_sha256']==mp['sha256'] and P['expected_gate_manifest_sha256']==fp['sha256']
assert P['reported_passed_target_order']==completed and P['original_master_status']==M['status']
assert P['original_gate_manifest_unchanged'] and P['all_current_target_and_failure_evidence_retained']
for k in ['proofs_executed','compilers_executed','checkers_executed','queries_executed','intakes_executed']:assert P[k]==0
eps=sum(len(E['modules'][n]['endpoints']) for n in completed)
assert M['new_endpoint_count']==eps
if len(completed)==len(order):assert M['status']==M['proof_gate_status']=='passed'
out={'schema':'native8-original-transport-and-prefix-inspection-v1','inspection_status':'PASS_METADATA_AND_PASSED_PREFIX_BINDINGS',
 'run_id':E['run_id'],'job_id':E['job_id'],'run_attempt':1,'publication_commit':E['publication_commit'],
 'master_status':M['status'],'proof_gate_status':M['proof_gate_status'],'master':mp,'gate_manifest':dict(fp,entries=len(F)),
 'source_commit':M['source_commit'],'source_tree':M['source_tree'],'source_plan_sha256':M['source_plan_sha256'],
 'input_pairs':E['accepted_input']['pairs'],'planned_targets':len(order),'individually_passed_targets':len(completed),
 'new_endpoint_count':eps,'original_native_result_zip':{'bytes':T['bytes'],'sha256':T['sha256']},
 'candidate_combined_pairs_from_original_packet':T['accepted_pair_count'],'next_intake_status':'NOT_RUN_BY_RECOVERY_LANE',
 'all_gate_manifest_hashes_match_original_extraction_index':True,'inherited_object_rescan_performed':False,
 'source_and_object_inputs_unchanged':M.get('source_and_object_inputs_unchanged'),
 'independent_deep_receipt_log_audit':'PENDING_PERIODIC_GLUING','targets':rows,
 'passed_stage_times_seconds':{k:{'count':len(v),'total':sum(v),'min':min(v) if v else None,'median':statistics.median(v) if v else None,'max':max(v) if v else None} for k,v in times.items()},
 'scope':'32 D2 source intervals and two conditional D3 intervals with the same D2Inverse premise. No complete source range, HeadRigid7, or P196 conclusion.',
 'memory_note':'The stage max_child_rss_so_far_kib is cumulative; no isolated per-leaf memory claim.',
 'recovery_lane_calls':{'proof':0,'checker':0,'intake':0,'query':0,'repack':0}}
raw=(json.dumps(out,indent=2,sort_keys=True)+'\n').encode()
path=R/'ACTUAL_RESULT_INSPECTION.json'
with path.open('xb') as f:f.write(raw)
print(json.dumps({'path':str(path),'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),'master_status':M['status'],'completed':len(completed),'endpoints':eps,'master':mp,'manifest':dict(fp,entries=len(F)),'original_result_zip':out['original_native_result_zip'],'stage_times':out['passed_stage_times_seconds']}))
