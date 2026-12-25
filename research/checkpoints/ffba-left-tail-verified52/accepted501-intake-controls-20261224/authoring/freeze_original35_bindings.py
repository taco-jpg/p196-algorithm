#!/usr/bin/env python3
"""Bind existing metadata/custody records without archive or adapter calls."""
from pathlib import Path
import hashlib, json, shutil
P=Path(__file__).resolve().parents[1]; T=P.parent; R=P/'actual_metadata/recovered'
S=P/'support/supplemental_git_evidence'
def read(p): return json.loads(p.read_text())
def pin(p):
 raw=p.read_bytes(); return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest()}
def blob(p):
 raw=p.read_bytes(); return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
def write(p,v):
 assert not p.exists(),str(p)
 p.parent.mkdir(parents=True,exist_ok=True); p.write_text(json.dumps(v,indent=2,sort_keys=True)+'\n')
def preserve(src,dst):
 assert not dst.exists(),str(dst)
 dst.parent.mkdir(parents=True,exist_ok=True); shutil.copyfile(src,dst); assert pin(src)==pin(dst)
inputs=read(P/'inputs.json'); report=read(P/'actual_metadata/report.json')
gate=read(R/'new_target_gate/receipt.json'); core=read(P/'accepted501_core.json')
prior=read(R/'published_intake/accepted488_core.json')
terminal=read(T/'root35/terminal35_publication_verified.json')
carrier=read(T/'root35/byte_custody_terminal_publication_verified.json')
trows={r['path']:r['sha'] for r in terminal['rows']}
custody=read(T/'original35/custody_verified.json')
tree=read(R/'published_controls/source_tree_binding.json')
controller=read(T/'root35/controller35_final_binding.json')
assert core['pairs'][:488]==prior['pairs'] and len(core['pairs'])==501
assert report['status']=='PASS_EXACT_ORIGINAL_ARCHIVE_METADATA_RECOVERY_ONLY'
assert report['metadata_bytes_read']==196450813
assert report['inputs_sha256']==pin(P/'inputs.json')['sha256']
activation=[]
for row in read(T/'root35/controller35_final_review_files.json'):
 src=Path(row['local_path']); assert pin(src)=={'bytes':row['bytes'],'sha256':row['sha256']}
 assert blob(src)==row['git_blob']
 name='review.json' if row['name']=='final_review.json' else row['name']
 preserve(src,S/'activation35'/name)
 activation.append({'path':name,**pin(src),'blob':row['git_blob'],'original_name':row['name'],
  'source_local_path':str(src),'origin':'EXACT_FINAL_REVIEW_FILE_WITH_RECORDED_GIT_BLOB'})
src=T/'root35/completion35_activation.json'; preserve(src,S/'activation35/activation.json')
activation.append({'path':'activation.json',**pin(src),'blob':None,'computed_git_blob_sha':blob(src),
 'source_local_path':str(src),'origin':'LATER_NATIVE_ACTIVATION_RECEIPT_INCLUDED_IN_CURRENT_PUBLICATION'})
assert len(activation)==16
original_sources={
 'root_original_review.json':T/'root35/original35_acceptance/root_acceptance.json',
 'independent_acceptance_review.json':T/'original35/independent_receipt_review/review.json',
 'original_custody_receipt.json':T/'original35/custody_verified.json'}
for name,src in original_sources.items(): preserve(src,S/'original35'/name)
passed=[r['module'] for r in gate['targets'] if r['status']=='PASSED']
failed=[r['module'] for r in gate['targets'] if r['status']=='FAILED_NOT_ACCEPTED']
blocked=[r['module'] for r in gate['targets'] if r['status']=='BLOCKED_MISSING_ACCEPTED_IMPORTS']
assert (len(passed),len(failed),len(blocked))==(13,3,13)
assert passed==[r['module'] for r in core['pairs'][488:]]
bindings={
 'schema':'p196-original-completion35-individual-outcomes/v1',
 'status':'ORIGINAL_RECEIPTS_TWO_ACCEPTANCE_REVIEWS_EXACT_RESTORED_ARCHIVE_AND_LOCAL_METADATA_PRESERVED',
 'run':51802970569,'job':160150227511,'run_attempt':1,
 'source_commit':'b46b5169afd98dd2065fe1145de7f95cf5155805',
 'workflow':'.github/workflows/ffba-completion35.yml',
 'artifact_id':17855232578,'artifact_bytes':541178142,
 'artifact_sha256':custody['original']['sha256'],'artifact_name':custody['original']['name'],
 'accepted_prior_pairs_unchanged':488,'individual_passes':13,'individual_endpoint_audits':24,
 'accepted_new_modules':passed,'failed_modules':failed,'blocked_modules':blocked,
 'whole_original_gate_passed':False,'old_source_compilations':0,'old_object_replays':0,
 'source_publication_commit':tree['source_commit'],
 'published_source_file_count':633,'published_control_file_count':35,
 'published_peer_review_files':1,'published_draft_peer_review_files':0,
 'published_peer_review_note':'Cap narrow review is within35 original controls. Final Root review/preflight are separate supplemental records.',
 'published_activation_records_in_controls':0,
 'controller_commit':controller['commit'],'controller_tree':controller['tree'],
 'supplemental_git_activation_file_count':16,'supplemental_git_activation_commit':inputs['original_head'],
 'supplemental_activation_records_are_original_zip_members':False,
 'supplemental_git_activation_records':activation,
 'supplemental_records_note':'Fifteen final review records have recorded Git blobs. The later native activation receipt is pinned without claiming a prior published blob or original ZIP membership.',
 'root_terminal_commit':terminal['commit'],'root_terminal_tree':terminal['tree'],
 'root_terminal_prefix':terminal['prefix'],
 'root_original_review_blob':trows['original35_acceptance/root_acceptance.json'],
 'root_exact501_core_blob':trows['original35_acceptance/accepted501_core.json'],
 'independent_acceptance_review_commit':terminal['commit'],
 'independent_acceptance_review_blob':trows['env_independent_review.json'],
 'root_expected501_order':'EXACT_ORIGINAL488_PREFIX_PLUS_ORIGINAL35_PASSED_TARGET_ORDER',
 'p196_decided':False}
hash_paths={
 'gate_sha256':R/'new_target_gate/receipt.json','intake_sha256':R/'intake.json',
 'plan_sha256':R/'plan.json','original_accepted488_manifest_sha256':R/'accepted488.json',
 'accepted488_core_sha256':R/'published_intake/accepted488_core.json',
 'accepted501_core_sha256':P/'accepted501_core.json','root_expected501_core_sha256':P/'accepted501_core.json',
 'source_manifest_sha256':R/'published_sources/manifest.json',
 'source_registry_sha256':R/'published_sources/registry.json',
 'source_interface_review_sha256':R/'published_controls/source_interface_review.json',
 'source_tree_binding_sha256':R/'published_controls/source_tree_binding.json',
 'hosted_static_validation_sha256':R/'static_review_validation.json',
 'root_original_review_sha256':original_sources['root_original_review.json'],
 'independent_acceptance_review_sha256':original_sources['independent_acceptance_review.json'],
 'original35_capture_receipt_sha256':T/'original35/custody_verified.json',
 'metadata_report_sha256':P/'actual_metadata/report.json',
 'metadata_reader_sha256':P/'recover_metadata.proposed192.py',
 'metadata_input_sha256':P/'inputs.json',
 'metadata_execution_receipt_sha256':P/'metadata_reader_execution.json',
 'metadata_actual_schedule_sha256':P/'actual_complete_read_schedule.json',
 'metadata_root_actual_review_sha256':T/'root35/metadata501_actual_root_review/review.json',
 'metadata_root_result_adoption_sha256':T/'root35/metadata501_actual_root_review/result_adoption.json'}
bindings.update({k:pin(v)['sha256'] for k,v in hash_paths.items()})
bindings.update({
 'plan_bytes':pin(R/'plan.json')['bytes'],
 'original_accepted488_manifest_bytes':pin(R/'accepted488.json')['bytes'],
 'original35_library_file_id':custody['library']['library_file_id'],
 'original35_library_backing_file_id':custody['library']['file_id'],
 'original35_library_filename':custody['library']['file_name'],
 'original35_library_payload':'LOSSLESS_GZIP_CARRIER_CONTAINING_EXACT_ORIGINAL_ZIP',
 'original35_library_create_calls':1,
 'original35_direct_transfers':'TWO_UNKNOWN_OUTCOMES_RETAINED; NO_SUCCESS_OR_FILE_REFERENCE_INFERRED',
 'carrier_terminal_commit':carrier['commit'],'carrier_terminal_tree':carrier['tree'],
 'carrier_artifact':custody['carrier'],'gzip':custody['gzip'],
 'native_restore_receipt':pin(T/'original35/native_restoration_receipt.json'),
 'library_save_receipt':pin(T/'original35/carrier/library_save_receipt.json'),
 'original_zip_crc':'METADATA_MEMBER_CRC_CHECKED; FULL_ARCHIVE_SHA256_MATCHED; INDIVIDUAL_BINARY_MEMBERS_UNOPENED',
 'metadata_execution_context':'LOCAL_STDLIB_METADATA_ONLY',
 'metadata_zip_members':9667,'metadata_prior_history_members':5995,
 'metadata_current_members':1725,'metadata_read_operations':7746,'metadata_unique_selectors':7720,
 'metadata_bytes_read':196450813,'metadata_budget_bytes':201326592,'metadata_calls':1,
 'object_member_reads':0,'accepted_proof_reruns':0,
 'historical_status_note':'Earlier reviews retain their pending-custody/queued-publication fields. Completed custody and metadata records are explicit later confirmations.'})
write(P/'original_completion35_bindings.json',bindings)
write(P/'original35_binding_freeze.json',{'status':'EXACT_FINAL_BINDINGS_FROZEN',
 'bindings':pin(P/'original_completion35_bindings.json'),'accepted501_core':pin(P/'accepted501_core.json'),
 'supplemental_records':19,'adapter_imports':0,'archive_reads':0,'proof_calls':0})
print(json.dumps(read(P/'original35_binding_freeze.json')))
