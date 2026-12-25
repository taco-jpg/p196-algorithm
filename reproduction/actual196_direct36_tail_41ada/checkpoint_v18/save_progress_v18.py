"""Preserve accepted ProfileWitness, terminal36tail, saved20282 and all v17 bytes."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib,json,zipfile
R=Path('/workspace/scratch/41adaf5a294f');P=R/'root_profile_quotient_encoder'
D=R/'inactive_tail_constructor/derivative';N=R/'inactive_tail_concrete_witness'
A=R/'inactive_profile_constructor';S=R/'post_v13_defect_delta/saved20282_binding/result_artifact'
OLD=P/'durable/v17/P196_IncomingProfile_Normalization_Progress.zip'
OLD_SHA='ad1f5c43bb322e5ca610eb2de763d12df3d097096509de6a12a8337dea911a4a'
def sha(b):return hashlib.sha256(b).hexdigest()
def read(p):return json.loads(p.read_bytes())
def enc(x):return (json.dumps(x,indent=2)+'\n').encode()
def ref(p,h=None):
 b=p.read_bytes();got=sha(b)
 if h:assert got==h,str(p)
 return {'path':str(p.relative_to(R)),'bytes':len(b),'sha256':got}
def main():
 assert sha(OLD.read_bytes())==OLD_SHA
 with zipfile.ZipFile(OLD) as z:
  assert len(z.namelist())==len(set(z.namelist()))
  payload={n:z.read(n) for n in z.namelist() if n!='MANIFEST.json'};pm=z.read('MANIFEST.json')
 previous=dict(payload);assert len(previous)==3546
 payload['history/v17_CURRENT_CHECKPOINT.json']=payload['CURRENT_CHECKPOINT.json'];payload['history/v17_MANIFEST.json']=pm
 cp=json.loads(payload['CURRENT_CHECKPOINT.json'])
 assert cp['p196_status']=='UNRESOLVED' and cp['complete_saved_refutation']=='UNPROVED'
 cp.update(schema='p196-actual196-root41ada-continuation-v18',previous_checkpoint_version=17,recorded_utc=datetime.now(timezone.utc).isoformat())
 t=D/'terminal_intake/run_51707123790/original_terminal_readback.json';tr=read(t)
 assert tr['status']=='PASS_ORIGINAL_ARTIFACT_AND_COMPLETE_QUERY_RECORDS' and tr['run_id']==51707123790 and tr['outcome']=='UNKNOWN'
 assert tr['terminal'] is None and tr['candidate_ready_for_existing_intake'] is False
 cp['inactive_tail_constructor_run'].update(status='COMPLETED_UNKNOWN_ORIGINAL_INTAKE_AND_PUBLICATION_COMPLETE',result='UNKNOWN_NO_VALIDATED_CANDIDATE',
  original_terminal_intake=ref(t,'8987f613a15089619b3bd006bed3f747acaf8aca922b7af5c1ea7e506f9a9d13'),
  result_commit='3dd4a8417e0f67db6f0c6c90a40593ef774f683a',publication=ref(D/'terminal_result_publication_readback.json'),
  original_archive_library_file_id='libfile_3a5f3f66434481918629af8b94c9e793',original_archive_library_version=0,
  original_archive_bytes=115735270,original_archive_sha256='709a0edf536cb3badfd021d8db528538ddcc182e7591613456820b0aba599766',
  actual_query=tr['query'],wall_seconds=1704.753745337,termination='single_solve_wall_limit',original_members=229,full_query_scans=1,
  native_query_repetition_forbidden=True,terminal_artifact_intake_repetition_forbidden=True)
 cp['inactive_tail_terminal_reader'].update(status='CORRECTED_ACTUAL_DISPATCH_BINDING_AND_SOLE_ORIGINAL_ARTIFACT_INTAKE_COMPLETE',
  corrected_source_commit='5ccbb14937f20ded7d653c6c97f7fe87190604da',bound_source_commit='fa35d4c5208317a2a9b6095dd84ef03284b543d7',
  bound_library_file_id='libfile_24c9799cf0d08191845286bc97c650a1',bound_library_version=0,binding_attempts=2,failed_first_binding_preserved=True,
  reader_calls=1,query_scans=1,actual_dispatch_review=ref(A/'terminal_actual_dispatch_review.json'))
 inv=N/'official_gate/invocations/InactiveTailProfileWitness.json'
 official=N/'official_gate/transport_kernel_verification/InactiveTailProfileWitness/attempt_0001/receipt.json'
 vr=read(N/'verification.json');iv=read(inv);orr=read(official);lr=read(N/'accepted_result_checkpoint/library_receipt.json')
 assert vr['status']==iv['status']==orr['status']=='PASS'
 assert vr['module_count']==1 and vr['fresh_kernel_replays']==1 and vr['fresh_endpoint_audits']==9
 assert iv['protected_before']==iv['protected_after'] and len(iv['expected_closure'])==77
 assert [x['stage'] for x in orr['steps']]==['official_kernel_replay','imported_axiom_audit'] and all(x['returncode']==0 for x in orr['steps'])
 cp['inactive_tail_profile_witness_source'].update(status='FULL_ONE_MODULE_NINE_ENDPOINT_ACCEPTANCE',
  actual_verification=ref(N/'verification.json','b37586a340671fb9ee2326552162bc09349ea8f4411a0e267246d86b026a31ee'),
  actual_object_sha256='11c86b07ce4e2c95083789f9ee7c3137e627a93bc75a52712bea33ed79df1ed4',actual_object_bytes=305000,
  actual_compile_receipt_sha256='2ed70cebe205108602fb83287f2492a618388e64523b1b757ebbed2db90eaf79',
  actual_invocation=ref(inv,'28cd3f302bdbbfd6bcbaeea61fc446ff63a0c602c75931f44b7166e115be898f'),
  actual_official=ref(official,'5a9a7c60d2e2257ac2b66aeec0b4becfd3be410c3d8ea671dba67a73dd59a116'),
  exact_ordered_audits=9,accepted_imports=76,same_object_closure=77,same_object_kernel_seconds=orr['steps'][0]['seconds'],imported_audit_seconds=orr['steps'][1]['seconds'],
  old_proof_replays=0,source_recompiles_during_official_gate=0,result_library_file_id=lr['library_file_id'],result_library_version=lr['version'],
  result_archive_sha256=lr['sha256'],result_archive_bytes=lr['bytes'],result_library_receipt=ref(N/'accepted_result_checkpoint/library_receipt.json'),
  semantic_scope='Simultaneous supported Rc/group/z/y/last/raw witnesses; same N/K; all45 finish sources and original safety retained.',
  full_numeric_CNF_completeness_claimed=False,constructor_binder_status_at_snapshot='PENDING_NEW_METADATA_BINDING')
 for name in ['accepted_result/publication_readback.json','accepted_result/publication_receipt.json']:
  if (N/name).is_file():cp['inactive_tail_profile_witness_source'][name]=ref(N/name)
 sr=read(S/'readback.json');sp=read(S/'publication_receipt.json')
 assert sr['status']=='PASS_ORIGINAL_TWO_MODULE_SIX_ENDPOINT_ACCEPTANCE' and sr['run_id']==51711968200
 assert sp['status']=='PASS_EXACT_REMOTE_ACCEPTED_RESULT'
 cp['saved20282_continuation']={'status':'FULL_TWO_MODULE_SIX_ENDPOINT_ACCEPTANCE','run_id':51711968200,'job_id':159858006504,
  'source_commit':'89b580ee60a0edba0cf4f66d0bb48f3a79fee2a1','result_commit':sp['commit'],
  'readback':ref(S/'readback.json','db06346d637a35a54cc120ff80b8049d6ca3fd22311f4464f8e0ca2d6e69cf37'),
  'primary_sha256':'157bf216f9e6afb3f8e07f627d0bb6bd438323f69a2468ff191ab41f59ba371c','publication':ref(S/'publication_receipt.json'),
  'artifact_id':17820046109,'artifact_bytes':9893220,'artifact_sha256':'d5fe53f20358dd83b00abaa60c69ebe70a126ee8e3c0bc0bb34921364aff36a0',
  'library_file_id':'libfile_5097b832fae08191b8732b13e97b06f4','library_version':0,'accepted_contiguous_actions':[20168,20282],'accepted_contiguous_count':115,
  'original_intake_owner':'/root/defect_research','redispatch_and_replay_forbidden':True,'full_saved22':'UNPROVED'}
 cp['inactive_profile_guard_constructor']={'status':'REVIEWED_ADAPTER_SOURCES_ACTUAL_PROFILE_THEOREM_ACCEPTED_NEW_CONTROLS_AND_BINDER_PENDING',
  'narrow_source':ref(A/'inactive_profile_adapter.py','b5f2aaec8b9c406f403ab863b169e6f5bf7c69c7227d932c0b0f6a7acf77e74a'),
  'collector_source':ref(A/'inactive_collector_adapter.py','4cb7a1c22a3e1acda364b92447dd6dd2e58f7828e1a0804005f365d802b4c948'),
  'narrow_review':ref(A/'narrow_independent_review.json'),'collector_review':ref(A/'review/independent_collector_source_review.json'),
  'source_commit':'59be22847eaf4150358dc020bcd10ae9434e7cdd','new_deriver_source':ref(A/'derivative/derive_source.py'),
  'new_source_deriver_execution_status':'NOT_EXECUTED_PENDING_ACTUAL_NEW_INPUTS','next_query_states':36,'unknown_cutoff_interval':[20,36],
  'operational_expected_additional_binary_clauses':392288,'expected_added_variables':0,
  'new_control_execution_status':'NOT_YET_EXECUTED','new_constructor_execution_status':'NOT_DISPATCHED',
  'automatic_collector_zero_propagation_claimed':False,'same_supported_witness_required':True,'full_numeric_CNF_completeness_claimed':False}
 cp['workspace_recovery']={'status':'HOST_RECOVERED_WITH_ORIGINAL_BYTES','earlier_offline_checkpoint':'e349c4912250b8a93ee28679bea57ada5908059e',
  'accepted_runtime_and_objects_rebuilt':False,'large_original_archives':'Library and exact tmp files, original locations kept as checked symlinks',
  'review_literal_failure_preserved':ref(N/'review_history/first_replay_attempt_0001/failure.json'),
  'saved20282_enospc_metadata_failure_preserved':ref(S/'metadata_write_failure.json')}
 cp['continuation_requirements']=[
  'P196 UNRESOLVED; original-DFA lower bound21; complete saved22 refutation UNPROVED.',
  'Distinct36tail run51707123790 completed UNKNOWN. Sole229-member full-query intake PASS, result3dd4a841. Never redispatch, redownload or rescan it.',
  'ProfileWitness1/9 actual strict compile/same-object official/audit PASS, primaryb37586a3, Librarylibfile_f572c12db3688191844180fec02baf4b. Never repeat accepted proof work.',
  'Continue the new simultaneous Rc/raw/collector constructor. Environment owns proof binder; Frontier owns new controls; Root owns source delta/packet; Defect owns inert operation wrappers. Retain all inherited proof scopes.',
  'No new36_profile query dispatched at this snapshot. Source reviews do not imply completed controls, numeric CNF equivalence or an invariant.',
  'Saved20282 FULL2/6; accepted20168–20282. Full22 UNPROVED. Preserve all failures and all previous checkpoint bytes.',
  'All old35/36/36tail/37/38 queries, preparations, original artifact intakes, controls and accepted proof phases remain completed; do not repeat.',
  'Organizer owns main. Continue research, publication and exact checkpoints; preserve other owners and task settings.']
 cp['durable_progress']={'library_file_id':'libfile_5bef816b104081918c675e70147926c8','version':17,'bytes':38899144,'sha256':OLD_SHA,'scope':'Previous completed archive; v18 has its own outer receipt.'}
 changed={}
 def add(path):
  if not path.is_file() or path.is_symlink() or '__pycache__' in path.parts or '.private.' in path.name or path.name.endswith('.tool.json'):return
  if path.suffix=='.zip' or path.name.endswith('.tmp') or path.stat().st_size>16*1024**2:return
  b=path.read_bytes();name=str(path.relative_to(R))
  if name in payload:
   if payload[name]==b:return
   dest='history/v17_payloads/'+name;assert dest not in payload;payload[dest]=payload[name];changed[name]=dest
  payload[name]=b
 for folder in [D,N,A,S,P/'durable/v17',R/'post_v13_defect_delta/peer_reviews']:
  assert folder.is_dir(),str(folder)
  for path in sorted(folder.rglob('*')):add(path)
 add(P/'completed_v16_v17_cache_relocation.json');add(Path(__file__))
 payload['CURRENT_CHECKPOINT.json']=enc(cp)
 for n,b in previous.items():assert payload['history/v17_CURRENT_CHECKPOINT.json' if n=='CURRENT_CHECKPOINT.json' else changed.get(n,n)]==b,n
 manifest={'schema':'p196-preserved-incoming-profile-progress-v18','previous_version':17,'previous_archive_sha256':OLD_SHA,
  'preserved_previous_payloads':len(previous),'updated_paths_preserved':changed,'files':[{'path':n,'bytes':len(b),'sha256':sha(b)} for n,b in sorted(payload.items())]}
 outdir=Path('/tmp/p196_root_progress_v18_41ada');outdir.mkdir(exist_ok=False);out=outdir/'P196_IncomingProfile_Normalization_Progress.zip'
 with zipfile.ZipFile(out,'x',zipfile.ZIP_DEFLATED,compresslevel=9) as z:
  for n,b in sorted(payload.items()):z.writestr(n,b)
  z.writestr('MANIFEST.json',enc(manifest))
 with zipfile.ZipFile(out) as z:
  assert len(z.namelist())==len(set(z.namelist()))==len(payload)+1
  for n,b in payload.items():assert z.read(n)==b,n
 local=P/'durable/v18';local.mkdir(parents=True,exist_ok=False);link=local/out.name;link.symlink_to(out)
 (P/'current_checkpoint_v18.json').write_bytes(payload['CURRENT_CHECKPOINT.json'])
 report={'path':str(out),'workspace_path':str(link),'bytes':out.stat().st_size,'sha256':sha(out.read_bytes()),'payloads':len(payload),
  'preserved_previous_payloads':len(previous),'all_crc_and_payload_bytes':'PASS','distinct36tail':'COMPLETED_UNKNOWN','profile_witness':'FULL_PASS_1_MODULE_9_ENDPOINTS',
  'saved20282':'FULL_PASS_2_MODULE_6_ENDPOINTS','new_profile_query':'NOT_DISPATCHED','P196':'UNRESOLVED','archive_on_tmp_with_workspace_symlink':True}
 (local/'archive_readback.json').write_bytes(enc(report));print(json.dumps(report))
if __name__=='__main__':main()
