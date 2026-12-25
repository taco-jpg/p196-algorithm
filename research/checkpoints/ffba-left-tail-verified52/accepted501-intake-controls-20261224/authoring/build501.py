#!/usr/bin/env python3
"""Assemble exact501 metadata controls; never import an adapter or open an archive."""
from pathlib import Path
import ast, hashlib, json, re, shutil
P=Path(__file__).resolve().parents[1]; T=P.parent
M=P/'actual_metadata'; R=M/'recovered'; B=R/'published_intake'; F=P/'draft'
def read(p): return json.loads(p.read_text())
def sha(b): return hashlib.sha256(b).hexdigest()
def pin(p):
 b=p.read_bytes(); return {'bytes':len(b),'sha256':sha(b)}
def write(p,v):
 p.parent.mkdir(parents=True,exist_ok=True); p.write_text(json.dumps(v,indent=2,sort_keys=True)+'\n')
def rawcopy(src,dst):
 dst.parent.mkdir(parents=True,exist_ok=True); shutil.copyfile(src,dst); assert pin(src)==pin(dst)
def functions(s):
 return {n.name:ast.get_source_segment(s,n) for n in ast.parse(s).body if isinstance(n,ast.FunctionDef)}
old_source=(B/'intake_reuse488.py').read_text()
old_config=read(B/'cohort_binding.json')
old_binding=read(T/'accepted488-preparation/publication_binding.json')
current=read(M/'current_metadata_pins.json'); prior=read(M/'prior_history_pins.json')
bindings=read(P/'original_completion35_bindings.json'); core=read(P/'accepted501_core.json')
report=read(M/'report.json'); manifest=read(R/'published_sources/manifest.json')
registry=read(R/'published_sources/registry.json'); gate=read(R/'new_target_gate/receipt.json')
plan=read(R/'plan.json'); tree=read(R/'published_controls/source_tree_binding.json')
assert len(old_binding['files'])==932 and len(prior)==5995 and len(current)==1725
assert core['pairs'][:488]==read(B/'accepted488_core.json')['pairs']
assert report['status']=='PASS_EXACT_ORIGINAL_ARCHIVE_METADATA_RECOVERY_ONLY'
assert report['metadata_bytes_read']==196450813
old_file_pins={r['relative_path']:{'sha256':r['sha256'],'bytes':r['bytes']} for r in old_binding['files']}
assert {p.relative_to(B).as_posix() for p in B.rglob('*') if p.is_file()}==set(old_file_pins)
for rel,want in old_file_pins.items(): assert pin(B/rel)==want,rel
assert not F.exists(),'Preserve any previous draft before rebuilding'
shutil.copytree(B,F/'prior488')
for name in ['accepted501_core.json','original_completion35_bindings.json']:rawcopy(P/name,F/name)
shutil.copytree(P/'support/supplemental_git_evidence',F/'supplemental_git_evidence')
origin_files={p.relative_to(F).as_posix():pin(p) for p in sorted((F/'supplemental_git_evidence').rglob('*')) if p.is_file()}
assert len(origin_files)==19
source_locators={}
for row in bindings['supplemental_git_activation_records']:
 rel='supplemental_git_evidence/activation35/'+row['path']
 assert origin_files[rel]=={'bytes':row['bytes'],'sha256':row['sha256']}
 source_locators[rel]={'recorded_git_blob':row['blob'],'local_source':row['source_local_path'],
  'origin':row['origin'],'original_name':row.get('original_name',row['path'])}
for name,original in [('root_original_review.json','original35_acceptance/root_acceptance.json'),
 ('independent_acceptance_review.json','env_independent_review.json')]:
 source_locators['supplemental_git_evidence/original35/'+name]={
  'commit':bindings['root_terminal_commit'],'path':bindings['root_terminal_prefix']+'/'+original,
  'git_blob_sha':bindings['root_original_review_blob' if name.startswith('root_') else 'independent_acceptance_review_blob']}
source_locators['supplemental_git_evidence/original35/original_custody_receipt.json']={
 'local_source':str(T/'original35/custody_verified.json'),
 'status':'EXACT_LATER_NATIVE_RESTORATION_AND_LIBRARY_RECEIPT_INCLUDED_IN_THIS_PUBLICATION',
 'carrier_terminal_commit':bindings['carrier_terminal_commit']}
origin={'schema':'p196-accepted501-supplemental-original-evidence-origin/v1',
 'status':'EXACT_CONTROLLER_REVIEW_AND_LATER_ACTIVATION_ACCEPTANCE_CUSTODY_RECORDS',
 'archive_members':False,'activation_record_count':16,'acceptance_custody_record_count':3,
 'original_activation_commit':bindings['source_commit'],'original_terminal_commit':bindings['root_terminal_commit'],
 'original_terminal_tree':bindings['root_terminal_tree'],'original_run':bindings['run'],'original_job':bindings['job'],
 'files':origin_files,'source_locators':source_locators,'accepted_proof_reruns':0,
 'original_archive_transfers':0,'library_creates':0,'metadata_confirmation_is_separate':True,
 'scope':'Fifteen Root final-controller review records and one later activation receipt remain outside original ZIP membership. Two acceptance reviews and completed custody are explicit later records. Historical pending fields remain unchanged. No supplemental record is treated as an original ZIP member.'}
write(F/'supplemental_git_evidence/origin.json',origin)
cohort_files={}
for alias,oldpin in old_config['cohort']['files'].items():
 if alias.startswith(('source_publication/','control_publication/')):continue
 alias=alias.replace('accepted486','accepted488')
 member=oldpin['member'].replace('accepted486','accepted488').replace('completion34_runner','completion35_runner')
 assert member in current,member
 cohort_files[alias]={**current[member],'member':member}
for member,p in current.items():
 if member.startswith('published_sources/'):
  cohort_files['source_publication/'+member[len('published_sources/'):]]={**p,'member':member}
 if member.startswith('published_controls/'):
  cohort_files['control_publication/'+member[len('published_controls/'):]]={**p,'member':member}
assert len(cohort_files)==686
passed=[r['module'] for r in gate['targets'] if r['status']=='PASSED']
failed=[r['module'] for r in gate['targets'] if r['status']=='FAILED_NOT_ACCEPTED']
blocked=[r['module'] for r in gate['targets'] if r['status']=='BLOCKED_MISSING_ACCEPTED_IMPORTS']
assert (len(passed),len(failed),len(blocked))==(13,3,13)
target_by_name={r['module']:r for r in manifest['targets']}
new_receipts=[]
for record in gate['targets']:
 if record['status']!='PASSED':continue
 row=target_by_name[record['module']]
 new_receipts.append({**{k:row[k] for k in ['module','source_sha256','source_utf8_bytes','imports','endpoints']},
  'object_sha256':record['object_sha256'],'receipt_sha256':record['builder_receipt_sha256'],
  'imported_audit_log_sha256':record['imported_endpoint_audit']['log_sha256']})
peer=read(F/'supplemental_git_evidence/activation35/review.json')
narrow=read(F/'supplemental_git_evidence/activation35/cap_independent_review.json')
publication=read(F/'supplemental_git_evidence/activation35/controller_publication_binding.json')
supplemental_files={**origin_files,'supplemental_git_evidence/origin.json':pin(F/'supplemental_git_evidence/origin.json')}
config={'schema':'p196-exact501-original-cohort-bindings/v1',
 'accepted_context':manifest['accepted_context'],
 'artifact':{k:bindings['artifact_'+k] for k in ['id','bytes','sha256']},
 'run':bindings['run'],'job':bindings['job'],'source_commit':bindings['source_commit'],
 'core488_sha256':pin(B/'accepted488_core.json')['sha256'],
 'core501_sha256':pin(F/'accepted501_core.json')['sha256'],
 'prior488_adapter_sha256':pin(B/'intake_reuse488.py')['sha256'],
 'preserved_original_bindings_sha256':pin(F/'original_completion35_bindings.json')['sha256'],
 'prior488_files':old_file_pins,'prior_history_members':prior,
 'cohort':{'label':'completion35','registry_key':'Completion35','new_modules':29,'new_endpoints':64,
  'passed':passed,'passed_endpoints':24,'failed':failed,'blocked':blocked,'files':cohort_files},
 'source_scope':manifest['scope'],'source_tree_contract':tree,
 'new_registry_roots':tree['new_registry_roots'],'new_original_tuple_receipts':new_receipts,
 'peer_review_contract':peer,'narrow_peer_review_contract':narrow,'controller_publication_contract':publication,
 'supplemental_git_files':supplemental_files,'supplemental_origin':'supplemental_git_evidence/origin.json',
 'supplemental_origin_contract':origin,
 'metadata_recovery':{'execution_context':'LOCAL_STDLIB_METADATA_ONLY','metadata_only':True,
  'run':None,'job':None,'head':None,'terminal_evidence_location':'metadata_recovery/',
  'publication':'PRESERVED_INSIDE_THIS_EXACT_CONTROL_PACKET',
  'report_sha256':pin(M/'report.json')['sha256'],
  'original_member_inventory_sha256':pin(M/'member_inventory.json')['sha256'],
  'prior_history_pins_sha256':pin(M/'prior_history_pins.json')['sha256'],
  'current_metadata_pins_sha256':pin(M/'current_metadata_pins.json')['sha256'],
  'reader_sha256':pin(P/'recover_metadata.proposed192.py')['sha256'],
  'inputs_sha256':pin(P/'inputs.json')['sha256'],
  'actual_schedule_sha256':pin(P/'actual_complete_read_schedule.json')['sha256'],
  'root_actual_adoption_sha256':pin(T/'root35/metadata501_actual_root_review/review.json')['sha256'],
  'root_result_adoption_sha256':pin(T/'root35/metadata501_actual_root_review/result_adoption.json')['sha256'],
  'local_execution_count':1,'exit_code':0,'session_id':46099,'completion_chunk_id':'ee9ca0',
  'metadata_read_operations':7746,'metadata_unique_selectors':7720,'metadata_bytes_read':196450813,
  'metadata_limit_bytes':201326592,'full_archive_sha256_verified':True,
  'object_member_reads':0,'proof_calls':0,'intake_calls':0,
  'custody_note':'Report fields about Library actions describe the reader only; completed lossless-carrier Library custody is preserved separately.'}}
write(F/'cohort_binding.json',config)
source=(P/'intake_reuse501.schema_draft.py.txt').read_text()
def constant(name,value):
 global source
 source,n=re.subn(r'^'+re.escape(name)+r' = .*$',name+' = '+json.dumps(value),source,count=1,flags=re.M)
 assert n==1,name
constant('CONFIG_SHA',pin(F/'cohort_binding.json')['sha256'])
constant('CORE501_SHA',config['core501_sha256'])
constant('BASE488_ADAPTER_SHA',config['prior488_adapter_sha256'])
constant('ORIGINAL_BINDINGS_SHA',config['preserved_original_bindings_sha256'])
path_deltas=[]
for name in ['PARSER_RELATIVE','BUILDER_RELATIVE']:
 old=json.loads(re.search(r'^'+name+r' = (.*)$',old_source,re.M)[1])
 draft=json.loads(re.search(r'^'+name+r' = (.*)$',source,re.M)[1])
 expected='prior488/'+old
 constant(name,expected)
 assert (F/expected).is_file()
 path_deltas.append({'name':name,'draft':draft,'final':expected,'exact_baseline_prefix_preserved':True,
  'resolved_file':pin(F/expected)})
assert 'PENDING_FINAL_CONFIG_FREEZE' not in source and 'PENDING_ORIGINAL35_METADATA_AND_CUSTODY' not in source
(F/'intake_reuse501.py').write_text(source)
# Parse source only; no import and no adapter function call.
new_funcs=functions(source)
identifier_funcs=functions((P/'intake_reuse501.identifier_draft.py').read_text())
protected=['bootstrap_pin','json_pin','history','file_pin','copy_prior_history','verify_prior_history',
 'verify_prior488_intake','check_context','evidence_pins','prepare','read_intake','main']
comparison=[]
for name in protected:
 assert new_funcs[name]==identifier_funcs[name],('protected function changed',name)
 comparison.append({'name':name,'sha256':sha(new_funcs[name].encode()),
  'exact_after_declared_identifier_normalization':True})
write(F/'author_validation/mechanism_comparison.json',{
 'schema':'p196-accepted501-protected-mechanism-comparison/v1',
 'status':'PASS_EXACT_NORMALIZED_MECHANISMS','baseline_sha256':pin(B/'intake_reuse488.py')['sha256'],
 'current_sha256':pin(F/'intake_reuse501.py')['sha256'],
 'identifier_scaffold_sha256':pin(P/'intake_reuse501.identifier_draft.py')['sha256'],
 'normalization':'Python token identifier/string count and cohort names only; exact original hash literals retained. No function executes.',
 'functions':comparison,'python_ast_parsed':True,'adapter_imported':False,'prepare_calls':0,'read_intake_calls':0})
write(F/'author_history/parser_path_correction.json',{
 'status':'SOURCE_ONLY_PATH_PREFIX_CORRECTION_BEFORE_ANY_ADAPTER_EXECUTION',
 'initial_draft':pin(P/'intake_reuse501.schema_draft.py.txt'),'changes':path_deltas,
 'cause':'Identifier replacement alone lost the old prior486 layer. Final constants prepend prior488/ to the entire exact old488 path.',
 'protected_function_changes':0,'adapter_imports':0})
metadata_files={name:M/name for name in ['report.json','member_inventory.json','prior_history_pins.json','current_metadata_pins.json']}
metadata_files.update({
 'recover_metadata.py':P/'recover_metadata.proposed192.py','inputs.json':P/'inputs.json',
 'reader_192_delta.json':P/'reader_192_delta.json',
 'actual_complete_read_schedule.json':P/'actual_complete_read_schedule.json',
 'expected_complete_read_schedule.json':P/'complete_read_schedule.expected.json',
 'measure_central_directory.py':P/'measure_central_directory.py',
 'execution.json':P/'metadata_reader_execution.json',
 'execution_intent.json':P/'metadata_reader_execution_intent.json',
 'tool_completion.json':P/'metadata_reader_tool_completion.json',
 'root_budget_delta_review.json':T/'root35/metadata501_192_root_review/review.json',
 'root_actual_read_authorization.json':T/'root35/metadata501_actual_root_review/review.json',
 'root_result_adoption.json':T/'root35/metadata501_actual_root_review/result_adoption.json',
 'baseline488_publication_binding.json':T/'accepted488-preparation/publication_binding.json',
 'original_receipt_pins.json':T/'root35/original35_receipt_extraction.json'})
for name,src in metadata_files.items():rawcopy(src,F/'metadata_recovery'/name)
custody_files={
 'custody_verified.json':T/'original35/custody_verified.json',
 'native_restoration_receipt.json':T/'original35/native_restoration_receipt.json',
 'library_save_receipt.json':T/'original35/carrier/library_save_receipt.json',
 'library_xattrs.json':T/'original35/carrier/library_xattrs.json',
 'carrier_extraction_receipt.json':T/'original35/carrier/carrier_extraction_receipt.json',
 'carrier_central_directory.json':T/'original35/carrier/carrier_central_directory.json',
 'root_carrier_terminal_adoption.json':T/'root35/byte_custody_terminal_adoption.json',
 'carrier_terminal_publication.json':T/'root35/byte_custody_terminal_publication_verified.json',
 'restore_original.py':T/'original35/carrier/extracted/published_controls/restore_original.py'}
for name,src in custody_files.items():rawcopy(src,F/'original_custody'/name)
for name in ['build501.py','freeze_original35_bindings.py','prepare_schema_draft.py','validate_peer_review_501.py.txt']:
 rawcopy(P/'authoring'/name,F/'authoring'/name)
for name in ['intake_reuse501.schema_draft.py.txt','intake_reuse501.identifier_draft.py','schema_draft_status.json','adapter_draft_status.json']:
 rawcopy(P/name,F/'author_history'/name)
rawcopy(P/'author_history/global_identifier_draft.py.txt',F/'author_history/global_identifier_draft.py.txt')
rawcopy(P/'author_history/global_identifier_draft_status.json',F/'author_history/global_identifier_draft_status.json')
for p in sorted((P/'author_history/schema_draft_generator').glob('*')):
 if p.is_file():rawcopy(p,F/'author_history/schema_draft_generator'/p.name)
write(P/'draft_summary.json',{'status':'SOURCE_ONLY_DRAFT_EXACT_CURRENT_SCHEMA_AND_METADATA',
 'files_before_final_validation_handoff_and_manifest':sum(p.is_file() for p in F.rglob('*')),
 'core':pin(F/'accepted501_core.json'),'original_bindings':pin(F/'original_completion35_bindings.json'),
 'adapter':pin(F/'intake_reuse501.py'),'config':pin(F/'cohort_binding.json'),
 'preserved_prior_files':932,'prior_history_members':5995,'cohort_aliases':686,
 'supplemental_files':len(supplemental_files),'protected_functions':12,
 'python_ast_parsed':True,'adapter_imported':False,'accepted_rows_calls':0,'prepare_calls':0,
 'read_intake_calls':0,'compiler_calls':0,'archive_reads_in_assembly':0,'object_reads':0})
print(json.dumps(read(P/'draft_summary.json')))
