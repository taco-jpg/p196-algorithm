from pathlib import Path
import hashlib,json,stat,zipfile
ROOT=Path('/workspace/scratch/6c01021eb5e1');W=ROOT/'work'
R=W/'physical_retry1_actual_51692481329';A=R/'original_members'
PREFIX='research/checkpoints/serotine62-odd-cut-periodization/physical_retry1_actual_51692481329'
PARENT='f4f2072f4fc990124746c7adc37ccc15a9ef6a60'
BASE_TREE='48f6d4097c1bd07244996621729f41f57e379a5f'
RUN=51692481329;JOB=159794027092;ARTIFACT=17811752476
h=lambda b:hashlib.sha256(b).hexdigest()
g=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def info(p):
 b=p.read_bytes();return {'bytes':len(b),'sha256':h(b),'git_blob':g(b)}
def meta(n):return {'repository':'taco-jpg/p196-algorithm','path':PREFIX+'/'+n,**info(R/n)}
def read(p):return json.loads(p.read_bytes())
def write(n,j):(R/n).write_bytes((json.dumps(j,indent=2,ensure_ascii=False)+'\n').encode())
def copy_exact(src,dst):
 b=src.read_bytes()
 if dst.exists():assert dst.read_bytes()==b,str(dst)
 else:dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(b)
 assert dst.read_bytes()==b
master=read(A/'receipt.json');pins=read(A/'pins.json');review=read(R/'independent_actual_review.json')
root_review=read(R/'root_inspection.json')
assert review['status']=='INDEPENDENT_ORIGINAL_ARTIFACT_TWO_NEW_ENDPOINTS_VERIFIED_WITH_TWO_ORIGINAL_INPUTS'
assert review['concrete_blockers']==[]
assert master['status']=='PHYSICAL_REMAINING_TWO_ENDPOINTS_PASSED_WITH_TWO_REUSED_TARGETS'
assert master['accepted_endpoint_count']==2 and master['all_target_endpoints_verified'] and master['dependency_bytes_unchanged']
assert master['verified_dependency_pairs']==371 and master['complete_source_closure_count']==373
assert master['native_processes_started']==7 and master['target_compilations']==master['target_replays']==master['imported_audits']==2
assert master['dependency_compilations']==master['dependency_replays']==0
assert master['pins_sha256']==info(A/'pins.json')['sha256']==review['original_released_pins']['sha256']
assert info(A/'receipt.json')['sha256']==review['original_master']['sha256']
assert root_review['status']=='ACTUAL_PHYSICAL_REMAINING_TWO_ENDPOINTS_VERIFIED_WITH_TWO_ORIGINAL_INPUTS'
assert info(R/'independent_actual_review.json')['sha256']=='61137afb1f0ccb63b74d7fcb1476c64b8a4e9a7a0cb5cef592d9970c9b7e4665'
run,jobs,artifacts=[read(R/n) for n in ['provider_run.json','provider_jobs.json','provider_artifacts.json']]
assert run['id']==RUN and run['head_sha']==master['workflow_commit'] and run['status']=='completed' and run['conclusion']=='success'
assert run['run_attempt']==1 and len(jobs['jobs'])==1 and jobs['jobs'][0]['id']==JOB and jobs['jobs'][0]['conclusion']=='success'
assert len(artifacts['artifacts'])==1 and artifacts['artifacts'][0]['id']==ARTIFACT
assert artifacts['artifacts'][0]['size_in_bytes']==info(R/'original_artifact.zip')['bytes']==5799478
assert info(R/'original_artifact.zip')['sha256']=='652b1768e5d63648e4cb042c74a47d1229e3ecc4e8cc6c2b57b96de8a03c5172'
members=read(R/'original_member_manifest.json')
assert members['member_count']==len(members['members'])==181
assert members['archive_sha256']==info(R/'original_artifact.zip')['sha256']
assert {p.relative_to(A).as_posix() for p in A.rglob('*') if p.is_file()}==set(members['members'])
with zipfile.ZipFile(R/'original_artifact.zip') as z:
 entries=z.infolist();assert len(entries)==181 and len({x.filename for x in entries})==181
 assert {x.filename for x in entries}==set(members['members'])
 for zi in entries:
  name=zi.filename;path=Path(name)
  assert not zi.is_dir() and not path.is_absolute() and '..' not in path.parts
  assert not stat.S_ISLNK((zi.external_attr>>16)&0xffff)
  b=z.read(zi);assert b==(A/name).read_bytes()
  actual={'bytes':len(b),'sha256':h(b),'git_blob':g(b)}
  assert actual==members['members'][name],name
assert sum(x['bytes'] for x in members['members'].values())==members['uncompressed_file_bytes']
for name,digest in pins['prepared_files'].items():assert info(A/'frozen_packet'/name)['sha256']==digest,name

modules={};dependencies={}
for i,verified in enumerate(review['new_accepted_endpoints']):
 m=verified['module'];short=m.rsplit('.',1)[-1];pin=pins['modules'][i];rec=master['modules'][i]
 assert pin['module']==rec['module']==m and rec['verified'] and rec['same_object']
 assert rec['prior_completed_modules']==master['completed_modules'][:i]
 source='original_members/'+rec['source_at_exit']['artifact']
 obj='original_members/'+rec['object_at_exit']['artifact']
 receipt='original_members/module_receipts/'+short+'.json'
 assert read(R/receipt)==rec
 sm,om,rm=meta(source),meta(obj),meta(receipt)
 assert sm['sha256']==verified['source']['sha256']==rec['source_sha256']==pin['source_sha256']
 assert om['sha256']==verified['object']['sha256']==rec['object_sha256_before_replay']==rec['object_sha256_after_replay']==rec['object_sha256_after_audit']
 assert om['bytes']==rec['object_bytes']==verified['object']['bytes']
 assert rec['imported_full_type_assertions'] and rec['imported_type_assertion_count']==1
 assert rec['dependency_bytes_unchanged'] and rec['source_unchanged']
 assert rec['imported_axioms']=={verified['endpoint']:verified['imported_axioms']}
 assert pin['endpoints']==[verified['endpoint']]
 audit='original_members/frozen_packet/'+pin['audit_file']
 assert meta(audit)['sha256']==verified['full_type_audit']['sha256']==pin['audit_sha256']
 assert verified['full_type_declaration'] in (R/audit).read_text()
 stages={}
 for name,s in rec['stages'].items():
  matches=[x for x in master['steps'] if x['label']==s['native_label']];assert len(matches)==1
  actual=matches[0];assert actual['status']=='PASSED' and actual['exit_code']==0
  log='original_members/logs/'+s['native_label']+'.log'
  assert meta(log)['sha256']==actual['log_sha256']==s['log_sha256']
  stages[name]={'original_summary':s,'original_stage':actual,'raw_log':meta(log)}
 if i==0:
  source_status='ACCEPTED_REPAIRED_SOURCE_AFTER_PRIOR_FAILED_COMPILE'
  history={'prior_run':51689239710,'prior_source_status':'FAILED_STRICT_COMPILE_NO_OBJECT',
   'prior_source_sha256':'11fb053637d15d6ea9c96085b509b7bc59dda1e5d66f95fb3d75f3ab5259bff5',
   'prior_source':meta('original_members/frozen_packet/physical_prefix_evidence/PhysicalFourVisibleReturnCore.failed.lean.txt'),
   'prior_module_receipt':meta('original_members/frozen_packet/physical_prefix_evidence/PhysicalFourVisibleReturnCore.failed.receipt.json'),
   'prior_failed_log':meta('original_members/frozen_packet/physical_prefix_evidence/03_PhysicalFourVisibleReturnCore_strict_compile.failed.log'),
   'prior_object':None,'prior_replay_or_audit':False,'accepted_repair_sha256':sm['sha256']}
 else:
  source_status='ACCEPTED_PREVIOUSLY_UNATTEMPTED_FROZEN_SOURCE'
  history={'prior_run':51689239710,'prior_source_status':'UNATTEMPTED_FROZEN_SOURCE_ONLY',
   'source_sha256_unchanged_from_prior_frozen_source':sm['sha256'],'prior_object':None,'prior_module_receipt':None,
   'prior_replay_or_audit':False}
 row={'status':'ACCEPTED_STRICT_COMPILE_SAME_OBJECT_REPLAY_FULL_TYPE_AXIOM_AUDIT',
  'source_status':source_status,'source_history':history,'source':sm,'object':om,'module_receipt':rm,
  'imports':pin['imports'],'endpoints':pin['endpoints'],'imported_axioms':rec['imported_axioms'],
  'audit_source':meta(audit),'full_intended_type_assertions':1,
  'complete_imported_type_declaration':verified['full_type_declaration'],
  'original_stage_records':stages,'per_module_dependency_postcheck_at_acceptance':True,
  'current_global_dependency_postcheck':True,'source_object_unchanged_through_own_three_stages':True,
  'canonical_replay_key':None,'local_source_path':str(R/source),'local_object_path':str(R/obj)}
 modules[m]=row
 dependencies[m]={'module':m,'group':'PHYSICAL_REMAINING_ACCEPTED2','imports':pin['imports'],
  'lean':{'member':'sources/'+m.replace('.','/')+'.lean','bytes':sm['bytes'],'sha256':sm['sha256']},
  'olean':{'member':'objects/'+m.replace('.','/')+'.olean','bytes':om['bytes'],'sha256':om['sha256']},
  'source_locator':sm,'object_locator':om,
  'acceptance':{'kind':'ACTUAL_ORIGINAL_STRICT_COMPILE_OFFICIAL_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_RECEIPTS',
   'canonical_replay_key':None,'run_id':RUN,'source_commit':master['workflow_commit'],
   'original_master_status':master['status'],'original_master_aggregate_accepted_count':2,
   'original_module_status':rec['status'],'original_master_sha256':meta('original_members/receipt.json')['sha256'],
   'original_module_receipt_sha256':rm['sha256'],'imported_full_type_assertions':True,
   'endpoints':pin['endpoints'],'per_module_dependency_postcheck_at_acceptance':True,'current_global_dependency_postcheck':True}}
assert list(modules)==master['completed_modules'] and len(modules)==2
prior=master['physical_prefix_input_reuse']
assert prior['original_master_status']=='FAILED' and prior['original_aggregate_accepted_count']==0
assert prior['accepted_endpoints']==2 and not prior['global_postfailure_dependency_checksum_claimed']
handoff={
 'schema':'p196-r62-physical-remaining-two-accepted-handoff-v1',
 'status':'ACTUAL_TWO_NEW_ENDPOINTS_ACCEPTED_WITH_TWO_ORIGINAL_PREFIX_INPUTS',
 'repository':'taco-jpg/p196-algorithm','publication_directory':PREFIX,
 'producer':{'run_id':RUN,'job_id':JOB,'artifact_id':ARTIFACT,'run_attempt':1,'workflow_id':run['workflow_id'],
  'source_commit':master['workflow_commit'],'held_checkpoint':pins['source_checkpoint_commit'],
  'status':run['status'],'conclusion':run['conclusion']},
 'original_artifact':{'id':ARTIFACT,**meta('original_artifact.zip'),'members':181},
 'original_master':meta('original_members/receipt.json'),'original_released_pins':meta('original_members/pins.json'),
 'original_provider_snapshots':{n:meta(n) for n in ['provider_run.json','provider_jobs.json','provider_artifacts.json','release_activation.json']},
 'root_actual_inspection':meta('root_inspection.json'),'root_prior_guard_review':meta('root_prior_run_guard_review.json'),
 'independent_acceptance_review':meta('independent_actual_review.json'),
 'independent_original_byte_review_script':meta('independent_actual_review.py'),
 'original_member_manifest':meta('original_member_manifest.json'),
 'new_module_count':2,'new_endpoint_count':2,'module_count':2,'endpoint_count':2,
 'accepted_modules':modules,'accepted_dependency_rows':dependencies,
 'original_master_status':master['status'],'original_master_aggregate_accepted_count':2,
 'already_accepted_prefix_reuse':{'accepted_modules':prior['accepted_modules'],'accepted_endpoints':2,
  'checkpoint_commit':'cee780ed7289616c1d7bf46c2266a13455c11c29',
  'original_record':prior,'handoff':meta('original_members/frozen_packet/physical_prefix_evidence/accepted_prefix_handoff.json'),
  'original_master':meta('original_members/frozen_packet/physical_prefix_evidence/original_master.json'),
  'original_failed_artifact':meta('original_members/frozen_packet/physical_prefix_evidence/original_failed_artifact.zip'),
  'new_native_actions_on_these_inputs':0},
 'runtime':master['runtime_reuse'],'native_limits':pins['resource_limits'],
 'reviewed_native_controller_sha256':master['reviewed_native_controller_sha256'],
 'actual_controller_sha256':master['runner_sha256'],'original_runtime_identity_stage':master['steps'][0],
 'original_runtime_identity_log':meta('original_members/logs/runtime_identity.log'),
 'reused_dependencies':{'pairs':371,'source_nodes':373,'retained_context_names':398,
  'selection':meta('original_members/frozen_packet/dependency_selection.json'),
  'original391_context':meta('original_members/frozen_packet/accepted_context_manifest.json.gz'),
  'words_transport':meta('original_members/frozen_packet/words_transport.json'),
  'periodic_transport':meta('original_members/frozen_packet/periodic_transport.json'),
  'complement_transport':meta('original_members/frozen_packet/clock_transport.json'),
  'absolute_transport':meta('original_members/frozen_packet/absolute_transport.json'),
  'physical_prefix_transport':meta('original_members/frozen_packet/physical_prefix_transport.json'),
  'original_reuse_record':master['accepted_proof_reuse'],'original_words_reuse_record':master['words_input_reuse'],
  'original_additional_reuse_record':master['additional_accepted_input_reuse'],
  'current_global_dependency_postcheck':True,'dependency_compilations':0,'dependency_replays':0},
 'source_history_qualification':{'old_run51689239710_status':'FAILED','old_run_aggregate_accepted_count':0,
  'old_run_final_global_postfailure_checksum_claimed':False,
  'old_first_two_endpoints_remain_accepted_from_their_own_completed_stages':True,
  'two_new_acceptances_only_in_this_run':True,'original_receipts_rewritten':False},
 'scope_qualification':{'whole_current_two_target_cohort_success':True,'total_physical_family_endpoints_across_two_runs':4,
  'not_four_new_acceptances_in_this_run':True,'canonical_whole_project_pass':False,
  'p196_proved_or_disproved':False,'actual196_application_proved':False,'canonical_replay_key_created':False},
 'preparation_actions':{'native_calls':0,'inspector_reruns':0,'proof_replays':0,'ref_updates':0,
  'runtime_downloads':0,'artifact_downloads':0,'original_receipts_rewritten':False}}
write('accepted_dependency_handoff.json',handoff)
for n in ['inspect_physical_visible_return_retry1_actual.py','inspect_physical_visible_return_retry1_actual.diff',
          'physical_retry1_actual_inspector_preparation.json','physical_retry1_actual_inspector_root_review.json']:
 copy_exact(W/n,R/'supporting/inspector'/n)
release=W/'physical_visible_return_retry1_release'
assert info(release/'pins.json')['sha256']==master['pins_sha256']
for p in sorted(release.rglob('*')):
 if p.is_file():copy_exact(p,R/'supporting/original_release'/p.relative_to(release))
held=ROOT/'physical_visible_return_retry1_held/reviews'
for p in sorted(held.rglob('*')):
 if p.is_file():copy_exact(p,R/'supporting/held_binding_reviews'/p.relative_to(held))
copy_exact(Path(__file__),R/'preparation/prepare_archive.py')
extras=[p.relative_to(R).as_posix() for p in sorted(R.iterdir()) if p.is_file() and p.name!='original_artifact.zip']
extras += [p.relative_to(R).as_posix() for folder in ['supporting','preparation'] for p in sorted((R/folder).rglob('*')) if p.is_file()]
archive={'schema':'p196-r62-physical-remaining-two-actual-archive-inputs-v1',
 'status':'ORIGINAL_SUCCESS_AND_TWO_NEW_ACCEPTANCES_PRESERVED',
 'parent_commit':PARENT,'base_tree':BASE_TREE,'source_commit':master['workflow_commit'],
 'run_id':RUN,'job_id':JOB,'artifact_id':ARTIFACT,'original_zip':meta('original_artifact.zip'),
 'original_member_count':181,'all_original_members_byte_equal_to_zip':True,
 'original_member_files':members['members'],'additional_evidence':{n:meta(n) for n in sorted(extras)},
 'actual_master_status':master['status'],'actual_master_aggregate_accepted_count':2,
 'new_accepted_modules':2,'new_accepted_endpoints':2,'reused_accepted_prefix_modules':2,
 'current_global_dependency_postcheck':True,'old_failed_run_global_postfailure_checksum_claimed':False,
 'supporting_history_outside_original_artifact':True,'original_receipts_and_logs_rewritten':False,'new_native_actions':0}
write('ARCHIVAL_INPUTS.json',archive)
known=set()
for n in ['physical_actual_publication_files.json','absolute_actual_publication_files.json',
          'clock_visible_cycle_accepted_publication_files.json','clock_retry1_actual_publication_files.json',
          'clock_retry1_publication_files.json','clock_failure_publication_files.json']:
 p=W/n
 if p.exists():
  j=read(p);rows=j['files'] if isinstance(j,dict) else j
  known.update(x['git_blob'] for x in rows)
for directory in ['physical_visible_return_retry1_held','physical_visible_return_bound_v3']:
 p=ROOT/directory/'PUBLICATION_MANIFEST.json'
 if p.exists():known.update(x['git_blob'] for x in read(p)['files'])
files=[]
for p in sorted(R.rglob('*')):
 if not p.is_file() or '__pycache__' in p.parts:continue
 b=p.read_bytes()
 try:b.decode('utf-8');enc='utf-8'
 except UnicodeDecodeError:enc='base64'
 n=p.relative_to(R).as_posix()
 files.append({'file':n,'path':PREFIX+'/'+n,'local':str(p),**info(p),'encoding':enc,'known_remote_blob':g(b) in known})
index={'schema':'p196-r62-physical-remaining-two-actual-publication-index-v1',
 'status':'ORIGINAL_SUCCESS_AND_TWO_NEW_ACCEPTANCES_READY_FOR_IMMUTABLE_PUBLICATION',
 'parent':PARENT,'base_tree':BASE_TREE,'prefix':PREFIX,'files':files}
(W/'physical_retry1_actual_publication_files.json').write_bytes((json.dumps(index,indent=2)+'\n').encode())
print(json.dumps({'handoff':meta('accepted_dependency_handoff.json'),'archive_manifest':meta('ARCHIVAL_INPUTS.json'),
 'files':len(files),'bytes':sum(x['bytes'] for x in files),
 'new_binary':[x for x in files if x['encoding']=='base64' and not x['known_remote_blob']],
 'new_text_count':sum(x['encoding']=='utf-8' and not x['known_remote_blob'] for x in files)},indent=2))

