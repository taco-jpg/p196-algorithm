from pathlib import Path
import hashlib,json,zipfile
ROOT=Path('/workspace/scratch/6c01021eb5e1');W=ROOT/'work';R=W/'physical_actual_51689239710';A=R/'artifact'
PREFIX='research/checkpoints/serotine62-odd-cut-periodization/physical_actual_51689239710'
PARENT='2acbcde0b6a1445ffae75dac5e0990abf0011821';BASE_TREE='2dc1148ece982205a44387f2777797c33cc4a7c5'
h=lambda b:hashlib.sha256(b).hexdigest()
g=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def info(p):
 b=p.read_bytes();return {'bytes':len(b),'sha256':h(b),'git_blob':g(b)}
def meta(n):return {'repository':'taco-jpg/p196-algorithm','path':PREFIX+'/'+n,**info(R/n)}
def read(p):return json.loads(p.read_bytes())
def write(n,j):
 (R/n).write_bytes((json.dumps(j,indent=2,ensure_ascii=False)+'\n').encode())
def copy_exact(src,dst):
 b=src.read_bytes()
 if dst.exists():assert dst.read_bytes()==b,str(dst)
 else:dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(b)
 assert dst.read_bytes()==b
master=read(A/'receipt.json');pins=read(A/'pins.json');review=read(R/'independent_acceptance_review.json')
assert review['status']=='ACTUAL_TWO_MODULE_TWO_ENDPOINT_PREFIX_ACCEPTED_WITH_FAILED_ENCLOSING_COHORT'
assert review['concrete_conflicts']==[] and review['accepted_module_count']==review['accepted_endpoint_count_by_independent_review']==2
assert master['status']=='FAILED' and master['accepted_endpoint_count']==0 and 'dependency_bytes_unchanged' not in master
modules={};dependencies={}
for i,verified in enumerate(review['accepted_prefix']):
 m=verified['module'];short=m.rsplit('.',1)[-1];pin=pins['modules'][i];rec=master['modules'][i]
 assert pin['module']==rec['module']==m and rec['verified'] and rec['prior_completed_modules']==master['completed_modules'][:i]
 source='artifact/'+rec['source_at_exit']['artifact'];obj='artifact/'+rec['object_at_exit']['artifact'];receipt='artifact/module_receipts/'+short+'.json'
 assert read(R/receipt)==rec
 sm,om,rm=meta(source),meta(obj),meta(receipt)
 assert sm['sha256']==verified['source']['sha256']==rec['source_sha256']
 assert om['sha256']==verified['object']['sha256']==rec['object_sha256_before_replay']==rec['object_sha256_after_replay']==rec['object_sha256_after_audit']
 assert om['bytes']==rec['object_bytes']
 stages={}
 for name,s in rec['stages'].items():
  matches=[x for x in master['steps'] if x['label']==s['native_label']];assert len(matches)==1
  actual=matches[0];assert actual['status']=='PASSED' and actual['exit_code']==0
  log='artifact/logs/'+s['native_label']+'.log';assert meta(log)['sha256']==actual['log_sha256']==s['log_sha256']
  stages[name]={'original_summary':s,'original_stage':actual,'raw_log':meta(log)}
 row={'status':'ACCEPTED_STRICT_COMPILE_SAME_OBJECT_REPLAY_FULL_TYPE_AXIOM_AUDIT','source_status':'ACCEPTED_ORIGINAL_SOURCE_IN_LATER_FAILED_COHORT',
  'source':sm,'object':om,'module_receipt':rm,'imports':pin['imports'],'endpoints':pin['endpoints'],
  'imported_axioms':rec['imported_axioms'],'audit_source':meta('artifact/frozen_packet/'+pin['audit_file']),
  'full_intended_type_assertions':verified['full_intended_type_assertions'],'original_stage_records':stages,
  'per_module_dependency_postcheck_at_acceptance':True,'source_object_unchanged_through_own_three_stages':True,
  'final_global_postfailure_checksum_claimed':False,'canonical_replay_key':None,
  'local_source_path':str(R/source),'local_object_path':str(R/obj)}
 modules[m]=row
 dependencies[m]={'module':m,'group':'PHYSICAL_ACCEPTED_PREFIX2','imports':pin['imports'],
  'lean':{'member':'sources/'+m.replace('.','/')+'.lean','bytes':sm['bytes'],'sha256':sm['sha256']},
  'olean':{'member':'objects/'+m.replace('.','/')+'.olean','bytes':om['bytes'],'sha256':om['sha256']},
  'source_locator':sm,'object_locator':om,
  'acceptance':{'kind':'ACTUAL_ORIGINAL_STRICT_COMPILE_OFFICIAL_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_RECEIPTS','canonical_replay_key':None,
   'run_id':51689239710,'source_commit':master['workflow_commit'],'original_master_status':'FAILED','original_master_aggregate_accepted_count':0,
   'original_module_status':rec['status'],'original_master_sha256':meta('artifact/receipt.json')['sha256'],'original_module_receipt_sha256':rm['sha256'],
   'imported_full_type_assertions':True,'endpoints':pin['endpoints'],'per_module_dependency_postcheck_at_acceptance':True,'final_global_postfailure_checksum_claimed':False}}
assert list(modules)==master['completed_modules'] and len(modules)==2
handoff={
 'schema':'p196-r62-physical-two-accepted-prefix-handoff-v1','status':'ACTUAL_TWO_MODULE_TWO_ENDPOINT_PREFIX_ACCEPTED_ENCLOSING_FAILED',
 'repository':'taco-jpg/p196-algorithm','publication_directory':PREFIX,
 'producer':{'run_id':51689239710,'job_id':159783316770,'artifact_id':17809524373,'run_attempt':1,'workflow_id':467448764,
  'source_commit':master['workflow_commit'],'held_checkpoint':pins['source_checkpoint_commit'],'status':'completed','conclusion':'failure'},
 'original_artifact':{'id':17809524373,**meta('original.zip'),'members':144},
 'original_master':meta('artifact/receipt.json'),'original_released_pins':meta('artifact/pins.json'),
 'original_provider_snapshots':{n:meta(n) for n in ['run.json','jobs.json','artifacts.json','original_job.log']},
 'root_actual_inspection':meta('root_actual_inspection.json'),'independent_acceptance_review':meta('independent_acceptance_review.json'),
 'independent_member_manifest':meta('independent_member_manifest.json'),
 'module_count':2,'endpoint_count':2,'accepted_modules':modules,'accepted_dependency_rows':dependencies,
 'original_cohort_modules':[r['module'] for r in pins['modules']],
 'original_master_status':'FAILED','original_master_aggregate_accepted_count':0,
 'remaining_modules':{
  pins['modules'][2]['module']:{'source_status':'FAILED_STRICT_COMPILE_NO_OBJECT','original_source':meta('artifact/target_sources/'+pins['modules'][2]['module'].replace('.','/')+'.lean'),'original_module_receipt':meta('artifact/module_receipts/PhysicalFourVisibleReturnCore.json'),'original_failed_log':meta('artifact/logs/03_PhysicalFourVisibleReturnCore_strict_compile.log'),'accepted':False,'object':None,'replay_requested':False,'imported_audit_requested':False,'failed_log_sorryAx_is_not_acceptance':True},
  pins['modules'][3]['module']:{'source_status':'UNATTEMPTED_FROZEN_SOURCE_ONLY','frozen_source':meta('artifact/frozen_packet/'+pins['modules'][3]['source_file']),'accepted':False,'object':None,'module_receipt':None}},
 'runtime':master['runtime_reuse'],'native_limits':pins['resource_limits'],
 'reviewed_native_controller_sha256':master['reviewed_native_controller_sha256'],'actual_controller_sha256':master['runner_sha256'],
 'original_runtime_identity_stage':master['steps'][0],'original_runtime_identity_log':meta('artifact/logs/runtime_identity.log'),
 'reused_dependencies':{'pairs':369,'original_gate_source_nodes':373,
  'selection':meta('artifact/frozen_packet/dependency_selection.json'),
  'original391_context':meta('artifact/frozen_packet/accepted_context_manifest.json.gz'),
  'words_transport':meta('artifact/frozen_packet/words_transport.json'),'periodic_transport':meta('artifact/frozen_packet/periodic_transport.json'),
  'complement_transport':meta('artifact/frozen_packet/clock_transport.json'),'absolute_transport':meta('artifact/frozen_packet/absolute_transport.json'),
  'original_reuse_record':master['accepted_proof_reuse'],'original_words_reuse_record':master['words_input_reuse'],
  'original_additional_reuse_record':master['additional_accepted_input_reuse'],'dependency_compilations':0,'dependency_replays':0,
  'per_module_postchecks_true_for_accepted_prefix':True,'global_postfailure_postcheck_field_present':False,'global_postfailure_postcheck_claimed':False},
 'scope_qualification':{'only_first_two_exact_endpoints_accepted':True,'third_and_fourth_unaccepted':True,'whole_cohort_success':False,
  'canonical_whole_project_pass':False,'p196_proved_or_disproved':False,'actual196_application_proved':False,'canonical_replay_key_created':False},
 'preparation_actions':{'native_calls':0,'inspector_reruns':0,'proof_replays':0,'ref_updates':0,'runtime_downloads':0,'original_receipts_rewritten':False}}
write('accepted_prefix_handoff.json',handoff)

for n in ['inspect_physical_visible_return_actual.py','inspect_physical_visible_return_actual.diff','inspect_physical_visible_return_actual.preparation.json','inspect_physical_visible_return_actual.root_review.json']:
 copy_exact(W/n,R/'supporting/inspector'/n)
assert info(W/'physical_visible_return_release/pins.json')['sha256']==master['pins_sha256']
for p in sorted((W/'physical_visible_return_release').rglob('*')):
 if p.is_file():copy_exact(p,R/'supporting/original_release'/p.relative_to(W/'physical_visible_return_release'))
held=ROOT/'physical_visible_return_bound_v3/reviews'
for p in sorted(held.rglob('*')):
 if p.is_file():copy_exact(p,R/'supporting/held_binding_reviews'/p.relative_to(held))
copy_exact(W/'review_physical_actual_original_bytes.py',R/'preparation/review_original_bytes.py')
copy_exact(Path(__file__),R/'preparation/prepare_archive.py')
original=read(R/'independent_member_manifest.json')
assert original['member_count']==144 and original['all_safe_original_members_exact'] and original['no_extra_extracted_members']
assert original['original_zip']['sha256']==info(R/'original.zip')['sha256']
assert {x['member'] for x in original['members']}=={p.relative_to(A).as_posix() for p in A.rglob('*') if p.is_file()}
for x in original['members']:
 m=info(A/x['member']);assert all(m[k]==x[k] for k in ['bytes','sha256','git_blob'])
extras=['run.json','jobs.json','artifacts.json','original_job.log','root_actual_inspection.json','independent_acceptance_review.json','independent_member_manifest.json','accepted_prefix_handoff.json']
extras += [p.relative_to(R).as_posix() for folder in ['supporting','preparation'] for p in sorted((R/folder).rglob('*')) if p.is_file()]
archive={'schema':'p196-r62-physical-first-prefix-archive-inputs-v1','status':'ORIGINAL_FAILED_COHORT_AND_GENUINE_ACCEPTED_PREFIX_PRESERVED',
 'parent_commit':PARENT,'base_tree':BASE_TREE,'source_commit':master['workflow_commit'],'run_id':51689239710,'job_id':159783316770,'artifact_id':17809524373,
 'original_zip':meta('original.zip'),'original_member_count':144,'all_original_members_byte_equal_to_zip':True,
 'original_member_files':original['members'],'additional_evidence':{n:meta(n) for n in sorted(extras)},
 'actual_master_status':'FAILED','actual_master_aggregate_accepted_count':0,'independently_accepted_prefix_modules':2,'independently_accepted_prefix_endpoints':2,
 'final_global_postfailure_checksum_claimed':False,'per_module_dependency_postchecks_at_acceptance':True,
 'third_failed_object_absent':True,'fourth_unattempted':True,'supporting_history_outside_original_artifact':True,
 'original_receipts_and_logs_rewritten':False,'new_native_actions':0}
write('ARCHIVAL_INPUTS.json',archive)
known=set()
held_manifest=read(ROOT/'physical_visible_return_bound_v3/PUBLICATION_MANIFEST.json')
known.update(x['git_blob'] for x in held_manifest['files'])
for n in ['absolute_actual_publication_files.json','clock_visible_cycle_accepted_publication_files.json','clock_retry1_actual_publication_files.json','clock_retry1_publication_files.json','clock_failure_publication_files.json']:
 p=W/n
 if p.exists():
  x=read(p);rows=x['files'] if isinstance(x,dict) else x
  known.update(r['git_blob'] for r in rows)
files=[]
for p in sorted(R.rglob('*')):
 if not p.is_file():continue
 b=p.read_bytes()
 try:b.decode('utf-8');enc='utf-8'
 except UnicodeDecodeError:enc='base64'
 n=p.relative_to(R).as_posix()
 files.append({'file':n,'path':PREFIX+'/'+n,'local':str(p),**info(p),'encoding':enc,'known_remote_blob':g(b) in known})
index={'schema':'p196-r62-physical-first-prefix-publication-index-v1','status':'ORIGINAL_FAILURE_AND_ACCEPTED_PREFIX_READY_FOR_IMMUTABLE_PUBLICATION','parent':PARENT,'base_tree':BASE_TREE,'prefix':PREFIX,'files':files}
(W/'physical_actual_publication_files.json').write_bytes((json.dumps(index,indent=2)+'\n').encode())
print(json.dumps({'handoff':meta('accepted_prefix_handoff.json'),'archive_manifest':meta('ARCHIVAL_INPUTS.json'),'files':len(files),'bytes':sum(r['bytes'] for r in files),'new_binary':[r for r in files if r['encoding']=='base64' and not r['known_remote_blob']],'new_text_count':sum(r['encoding']=='utf-8' and not r['known_remote_blob'] for r in files)},indent=2))

