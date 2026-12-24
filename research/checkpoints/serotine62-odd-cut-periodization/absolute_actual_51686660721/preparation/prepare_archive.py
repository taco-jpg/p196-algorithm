#!/usr/bin/env python3
"""Build copy-only accepted-clock handoff from the original actual records."""
from pathlib import Path
import hashlib,json
ROOT=Path('/workspace/scratch/6c01021eb5e1')
R=ROOT/'work/absolute_actual_51686660721'
A=R/'artifact'
PREFIX='research/checkpoints/serotine62-odd-cut-periodization/absolute_actual_51686660721'
sha=lambda b:hashlib.sha256(b).hexdigest()
git=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def meta(path):
 b=(R/path).read_bytes()
 return {'repository':'taco-jpg/p196-algorithm','path':PREFIX+'/'+path,'bytes':len(b),'sha256':sha(b),'git_blob':git(b)}
def write(name,j):
 (R/name).write_text(json.dumps(j,indent=2,ensure_ascii=False)+'\n')
master=json.loads((A/'receipt.json').read_bytes())
pins=json.loads((A/'pins.json').read_bytes())
types=json.loads((A/'frozen_packet/intended_types.json').read_bytes())
run=json.loads((R/'run.json').read_bytes())
jobs=json.loads((R/'jobs.json').read_bytes())
artifacts=json.loads((R/'artifacts.json').read_bytes())
independent=json.loads((R/'independent_acceptance_review.json').read_bytes())
assert master['status']=='ABSOLUTE_VISIBLE_CYCLE_ONE_ENDPOINT_PASSED'
assert master['all_target_endpoints_verified'] and master['accepted_endpoint_count']==1
assert master['workflow_run']=='51686660721' and master['workflow_commit']=='249b7c068aff532cc290bded689b7791a2911a6d'
assert master['dependency_compilations']==master['dependency_replays']==0 and master['verified_dependency_pairs']==346
assert master['dependency_bytes_unchanged'] and master['target_compilations']==master['target_replays']==master['imported_audits']==1
assert run['id']==51686660721 and run['status']=='completed' and run['conclusion']=='success'
assert len(master['modules'])==1
modules={}
for i,(pin,target) in enumerate(zip(pins['modules'],master['modules'])):
 m=pin['module'];short=m.rsplit('.',1)[-1]
 assert m==target['module'] and target['verified'] and target['same_object'] and target['source_unchanged']
 assert target['imported_full_type_assertions'] and target['imported_type_assertion_count']==len(pin['endpoints'])
 source='artifact/target_sources/'+m.replace('.','/')+'.lean'
 obj='artifact/target_objects/'+m.replace('.','/')+'.olean'
 receipt='artifact/module_receipts/'+short+'.json'
 source_meta,object_meta,receipt_meta=meta(source),meta(obj),meta(receipt)
 assert source_meta['bytes']==pin['source_bytes'] and source_meta['sha256']==pin['source_sha256']==target['source_sha256']
 assert object_meta['bytes']==target['object_bytes'] and object_meta['sha256']==target['object_sha256_before_replay']==target['object_sha256_after_replay']==target['object_sha256_after_audit']
 assert json.loads((R/receipt).read_bytes())==target
 stage_records={}
 for stage,summary in target['stages'].items():
  actual=[x for x in master['steps'] if x['label']==summary['native_label']]
  assert len(actual)==1
  entry=actual[0];assert entry['status']=='PASSED' and entry['exit_code']==0
  log='artifact/logs/'+Path(entry['log_file']).name
  assert meta(log)['sha256']==summary['log_sha256']==entry['log_sha256']
  stage_records[stage]={'original_summary':summary,'original_stage':entry,'raw_log':meta(log)}
 modules[m]={
  'status':'ACCEPTED_STRICT_COMPILE_SAME_OBJECT_REPLAY_FULL_TYPE_AXIOM_AUDIT',
  'source_status':'ACCEPTED_ACTUAL_ABSOLUTE_START_SOURCE',
  'source':source_meta,'object':object_meta,'module_receipt':receipt_meta,
  'imports':pin['imports'],'endpoints':pin['endpoints'],'imported_axioms':target['imported_axioms'],
  'full_intended_type_assertions':types['modules'][m]['assertions'],
  'audit_source':meta('artifact/frozen_packet/'+pin['audit_file']),
  'original_stage_records':stage_records,
  'source_object_unchanged_through_all_stages':True,
  'object_is_newly_emitted_by_this_actual_run':True,
  'dependency_lean':{'member':'sources/'+m.replace('.','/')+'.lean','bytes':source_meta['bytes'],'sha256':source_meta['sha256']},
  'dependency_olean':{'member':'objects/'+m.replace('.','/')+'.olean','bytes':object_meta['bytes'],'sha256':object_meta['sha256']},
  'local_source_path':str(R/source),'local_object_path':str(R/obj),
 }
handoff={
 'schema':'p196-r62-absolute-one-accepted-module-handoff-v1',
 'status':'ACTUAL_ONE_MODULE_ONE_ENDPOINT_ACCEPTED',
 'repository':'taco-jpg/p196-algorithm','publication_directory':PREFIX,
 'producer':{'run_id':51686660721,'job_id':159774795215,'run_attempt':1,
  'source_commit':'249b7c068aff532cc290bded689b7791a2911a6d',
  'workflow_id':467434723,'status':'completed','conclusion':'success'},
 'original_artifact':{'id':17809262001,**meta('original.zip'),'members':84},
 'original_master':meta('artifact/receipt.json'),'original_released_pins':meta('artifact/pins.json'),
 'original_run_json':meta('run.json'),'original_jobs_json':meta('jobs.json'),'original_artifacts_json':meta('artifacts.json'),
 'original_job_log':meta('original_job.log'),
 'root_actual_inspection':meta('root_actual_inspection.json'),
 'independent_acceptance_review':meta('independent_acceptance_review.json'),
 'module_count':1,'endpoint_count':1,'accepted_modules':modules,
 'runtime':master['runtime_reuse'],'native_limits':pins['resource_limits'],
 'reviewed_native_controller_sha256':master['reviewed_native_controller_sha256'],
 'actual_controller_sha256':master['runner_sha256'],
 'reused_dependencies':{
  'pairs':346,
  'selection':meta('artifact/frozen_packet/dependency_selection.json'),
  'original_391_context':meta('artifact/frozen_packet/accepted_context_manifest.json.gz'),
  'additional_two_words_context':meta('artifact/frozen_packet/words_transport.json'),
  'original_proof_reuse_record':master['accepted_proof_reuse'],
  'original_words_reuse_record':master['words_input_reuse'],
  'dependency_bytes_unchanged':master['dependency_bytes_unchanged'],
  'dependency_compilations':0,'dependency_replays':0,
  'historical_audit_qualifications_preserved':True,
 },
 'source_history':{'accepted_target_source_sha256':source_meta['sha256'], 'accepted_binding_held_checkpoint':'2af87aea581eda8de1d7ece778455a995ced12b7'},
 'scope_qualification':{'p196_proved_or_disproved':False,'physical_four_new_targets_accepted':False,'canonical_whole_project_pass':False,'canonical_replay_key_created':False},
 'preparation_actions':{'native_calls':0,'old_proof_replays':0,'ref_updates':0,'runtime_downloads':0,'original_receipts_rewritten':False}
}

# Add actual reuse provenance without creating a canonical replay key.
for row in modules.values():
 row['canonical_replay_key']=None
 row['acceptance_evidence_kind']='ACTUAL_ORIGINAL_STRICT_COMPILE_OFFICIAL_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_RECEIPTS'
handoff['original_artifact']['id']=17809262001
handoff['independent_member_manifest']=meta('independent_member_manifest.json')
handoff['original_runtime_identity_stage']=[x for x in master['steps'] if x['label']=='runtime_identity'][0]
handoff['original_runtime_identity_log']=meta('artifact/logs/runtime_identity.log')
handoff['reused_dependencies'].update({
 'periodic_segment_transport':meta('artifact/frozen_packet/periodic_transport.json'),
 'accepted_complement_transport':meta('artifact/frozen_packet/clock_transport.json'),
 'original_additional_input_reuse_record':master['additional_accepted_input_reuse'],
 'StationaryClockCore_used':False})
assert independent['status']=='ACTUAL_ONE_MODULE_ONE_ENDPOINT_ACCEPTED_BY_INDEPENDENT_RAW_EVIDENCE_REVIEW'
assert independent['all_original_members_exact'] and independent['all_71_frozen_files_exact']
assert independent['concrete_conflicts']==[]
assert len(jobs['jobs'])==1 and jobs['jobs'][0]['id']==159774795215 and jobs['jobs'][0]['conclusion']=='success'
assert artifacts['artifacts'][0]['id']==17809262001
assert run['head_sha']=='249b7c068aff532cc290bded689b7791a2911a6d'
assert run['workflow_id']==467434723 and run['run_attempt']==1
assert all(row['imported_axioms']=={row['endpoints'][0]:['propext','Quot.sound']} for row in modules.values())
write('accepted_dependency_handoff.json',handoff)
import zipfile
raw=(R/'original.zip').read_bytes()
assert len(raw)==2299160 and sha(raw)=='51b7f36ea76f09963305055c1a5692bef3ff8309d95367edfedd64b7b094442d'
with zipfile.ZipFile(R/'original.zip') as z:
 names=[n for n in z.namelist() if not n.endswith('/')]
 assert len(names)==len(set(names))==84
 assert all(not n.startswith('/') and '..' not in Path(n).parts for n in names)
 assert set(names)=={p.relative_to(A).as_posix() for p in A.rglob('*') if p.is_file()}
 for n in names: assert z.read(n)==(A/n).read_bytes(),n
original_members=[{'file':'artifact/'+n,**meta('artifact/'+n)} for n in sorted(names)]
def copy_exact(src,dst):
 b=src.read_bytes()
 if dst.exists(): assert dst.read_bytes()==b,str(dst)
 else: dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(b)
 assert dst.read_bytes()==b
snapshot=ROOT/'work/absolute_visible_release_intake'
for p in sorted(snapshot.rglob('*')):
 if p.is_file():copy_exact(p,R/'supporting/release_snapshot'/p.relative_to(snapshot))
copy_exact(ROOT/'work/clock_visible_cycle_release/activation_observation.json',R/'supporting/activation_observation_corrected.json')
held=ROOT/'clock_visible_cycle_accepted_hosted/reviews'
for p in sorted(held.rglob('*')):
 if p.is_file():copy_exact(p,R/'supporting/held_control_reviews'/p.relative_to(held))
copy_exact(Path(__file__),R/'preparation/prepare_archive.py')

extra=['run.json','jobs.json','artifacts.json','original_job.log','root_actual_inspection.json','independent_acceptance_review.json','independent_member_manifest.json','accepted_dependency_handoff.json']
extra += [p.relative_to(R).as_posix() for folder in ('supporting','preparation') for p in sorted((R/folder).rglob('*')) if p.is_file()]
archive={
 'schema':'p196-r62-absolute-actual-archive-inputs-v1','status':'ORIGINAL_ACTUAL_SUCCESS_PRESERVED',
 'parent_commit':'249b7c068aff532cc290bded689b7791a2911a6d','base_tree':'d61f81045b0d7da92cc3bad70b425d8fd31dea09',
 'run_id':51686660721,'job_id':159774795215,'artifact_id':17809262001,
 'original_zip':meta('original.zip'),'original_member_count':84,
 'all_original_members_byte_equal_to_zip':True,'original_member_files':original_members,
 'additional_evidence':{n:meta(n) for n in sorted(extra)},
 'actual_status':master['status'],'accepted_modules':1,'accepted_endpoints':1,
 'supporting_history_is_outside_original_artifact':True,
 'original_activation_snapshots_remain_historical_pending_observations':True,
 'original_receipts_and_logs_rewritten':False,'new_native_actions':0}
write('ARCHIVAL_INPUTS.json',archive)
FIELDS=ROOT/'work/Agent81ExistingFieldDefinitions'
FPREFIX='research/checkpoints/serotine62-odd-cut-periodization/agent81_existing_field_definitions'
field_handoff=json.loads((FIELDS/'handoff.json').read_bytes())
assert len(field_handoff['sources'])==14
assert len(list((FIELDS/'sources').glob('*.lean.txt')))==14
for item in field_handoff['sources']:
 b=Path(item['local_path']).read_bytes()
 assert len(b)==item['bytes'] and sha(b)==item['sha256'] and git(b)==item['source_git_blob']
known=set()
for n in ('clock_visible_cycle_accepted_publication_files.json','clock_retry1_actual_publication_files.json','clock_retry1_publication_files.json','clock_failure_publication_files.json'):
 p=ROOT/'work'/n
 if p.exists():
  index=json.loads(p.read_bytes())
  if isinstance(index,dict):index=index['files']
  known.update(row['git_blob'] for row in index)
files=[]
for root,prefix in ((R,PREFIX),(FIELDS,FPREFIX)):
 for p in sorted(root.rglob('*')):
  if not p.is_file():continue
  b=p.read_bytes()
  try:b.decode('utf-8');encoding='utf-8'
  except UnicodeDecodeError:encoding='base64'
  rel=p.relative_to(root).as_posix()
  files.append({'group':prefix.rsplit('/',1)[1],'file':rel,'path':prefix+'/'+rel,'local':str(p),
   'bytes':len(b),'sha256':sha(b),'git_blob':git(b),'encoding':encoding,'known_remote_blob':git(b) in known})
index={'schema':'p196-r62-absolute-actual-publication-index-v1','parent':archive['parent_commit'],'base_tree':archive['base_tree'],
 'status':'COPY_ONLY_PUBLICATION_PREPARED_NO_NATIVE_NO_REFS','files':files}
(ROOT/'work/absolute_actual_publication_files.json').write_bytes((json.dumps(index,indent=2)+'\n').encode())
print(json.dumps({'handoff':meta('accepted_dependency_handoff.json'),'archive_manifest':meta('ARCHIVAL_INPUTS.json'),
 'groups':{g:{'files':sum(r['group']==g for r in files),'bytes':sum(r['bytes'] for r in files if r['group']==g)} for g in sorted(set(r['group'] for r in files))},
 'new_binary':[r for r in files if r['encoding']=='base64' and not r['known_remote_blob']],
 'new_text_count':sum(r['encoding']=='utf-8' and not r['known_remote_blob'] for r in files)},indent=2))

