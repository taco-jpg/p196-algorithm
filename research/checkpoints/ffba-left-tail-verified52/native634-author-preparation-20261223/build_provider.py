"""Author inactive original633 provider by exact executed633 byte delta."""
from common import *

old_spec_text = text(OLD/'provider/copy632_spec.json')
old_spec = json.loads(old_spec_text)
old_source = text(OLD/'provider/copy_original632_selected309.py')
inputs = {
 'core645.json':CORE_TEXT, 'original633_acceptance.json':ACCEPTANCE_TEXT,
 'retained_artifact_metadata.json':text(INTAKE/'artifacts_api.json'),
 'original633_target_plan.json':OLD_PLAN_TEXT, 'prior_selected309_pairs.json':OLD_SELECTED_TEXT,
 'prior_copy632_spec.json':old_spec_text, 'selected310_pairs.json':js(SELECTED),
 'historical_inventory_downloader.py':text(OLD/'controls/historical_inventory_downloader.py'),
 'evidence/original_workflow.yml.txt':text(OLD/'controls/workflow.template.yml.txt'),
 'evidence/original_run_new_targets.py.txt':text(OLD/'controls/run_new_targets.py'),
 'evidence/original_restore_runtime36.py.txt':text(OLD/'controls/restore_runtime36.py'),
 'evidence/original_candidate_binding.json':CANDIDATE_TEXT,
 'history/copy_original632_selected309.py':old_source,
 'adopted_peers/native633_cap_full_review.json':text(BASE/'native633_cap_peer/review.json'),
 'adopted_peers/native633_root_gate.json':text(BASE/'native633_root_peer/review.json'),
 'root_authority/ROOT_SCOPE.json':SCOPE_TEXT,
 'root_authority/accepted310_closure.json':CLOSURE_TEXT,
}
authorization = {
 'schema':'p196-original633-exact-transport-authorization/v1', 'status':'INACTIVE_PREPARATION_ONLY_ROOT_ACTIVATION_REQUIRED',
 'authority':'Root authorized fixed native634 continuation from exact original633 artifact. Preserve the artifact-specific enclosing-size expansion rule, all member/type/path/copy checks and native guards. No acquisition or execution during preparation.',
 'artifact_id':ARTIFACT_ID,'artifact_bytes':ARTIFACT_BYTES,'artifact_sha256':ARTIFACT_SHA,
 'max_expanded_member_bytes':ARTIFACT_BYTES,'max_members':10000,'proof_member_max_bytes':67108864,
 'selected_pairs':310,'selected_pair_bytes':PAIR_BYTES,'selected_member_bodies':621,
 'selected_total_bytes':TOTAL_BYTES,'proof_guards_unchanged':OLD_PLAN['resources'],
 'upload_only_rule':'Advance only the existing exact enclosing-ZIP exclusion to the new provider destination; retain all copied inputs, runtime ZIP, controls and complete/partial evidence. No deletion.'}
inputs['transport_bound_authorization.json'] = js(authorization)
artifact = json.loads(inputs['retained_artifact_metadata.json'])['artifacts'][0]
require(artifact == INTAKE_SCOPE['original_artifact'] and artifact['id'] == ARTIFACT_ID
        and artifact['size_in_bytes'] == ARTIFACT_BYTES and artifact['digest'] == 'sha256:'+ARTIFACT_SHA, 'Exact original633 artifact metadata')
runtime = copy.deepcopy(old_spec['auxiliary_runtime_archive'])
runtime['archive_suffix'] = RUNTIME_SUFFIX
runtime['original_absolute_path'] = '/home/runner/work/_temp/'+RUNTIME_SUFFIX
spec = {
 'schema':'p196-original633-selected310-byte-provider-spec/v1','status':'INACTIVE_METADATA_ONLY_NOT_EXECUTED',
 'artifact':{'id':ARTIFACT_ID,'size_in_bytes':ARTIFACT_BYTES,'sha256':ARTIFACT_SHA,'workflow_run':artifact['workflow_run']},
 'authority':{'accepted_count':645,'core_sha256':CORE_SHA,'accepted_publication':AUTHORITY_COMMIT},
 'original':{'run':ORIGINAL_RUN,'job':ORIGINAL_JOB,'attempt':1,'head':ORIGINAL_HEAD,'tree':ORIGINAL_TREE,
   'original_log_acquisition':'PERMANENTLY_CLOSED_NOT_READ_BY_PROVIDER',
   'acceptance_sha256':identity(ACCEPTANCE_TEXT)['sha256'],'successful_prefix_ordinals':[645],
   'failed_target_position':2,'no_failed_target_object_selected':True},
 'selected_pairs':310,'selected_source_object_members':620,'selected_pair_bytes':PAIR_BYTES,
 'selected_manifest':{'path':'selected310_pairs.json',**identity(inputs['selected310_pairs.json'])},
 'selected_groups':{'ORIGINAL633_SELECTED309_INPUT':309,'ORIGINAL633_ACCEPTED_PREFIX_TARGET':1},
 'auxiliary_runtime_archive':runtime,'selected_total_bytes':TOTAL_BYTES,'opened_member_body_limit':621,
 'member_identity':{**copy.deepcopy(old_spec['member_identity']),
   'reviewed_work_roots':[MAIN_ROOT,RUNTIME_SUFFIX.rsplit('/',1)[0]],
   'scope':'Only620 exact accepted source/object bodies and one saved runtime ZIP body may be opened. No original log or other nested archive body is opened.'},
 'guards':{**copy.deepcopy(old_spec['guards']),'max_archive_expanded_bytes':ARTIFACT_BYTES,'transport_disk_free_minimum_bytes':MINIMUM_FREE},
 'explicit_transport_bound_delta':{
   'prior_provider_sha256':identity(old_source)['sha256'],
   'prior_expanded_bytes':old_spec['guards']['max_archive_expanded_bytes'],'new_expanded_bytes':ARTIFACT_BYTES,
   'new_bound_equals_exact_enclosing_artifact_bytes':True,'executed_upload_compression_level':0,
   'authority':authorization['authority'],'authorization_file':'transport_bound_authorization.json',
   'excluded_enclosing_original632_zip':{
      'archive_suffix':'p196_native633_original632_copy309/P196_Original632_52023951421.zip',
      'expected_bytes':997355313,'excluded_by_executed_upload':True,'body_open_or_extraction_allowed':False},
   'proof_guards':copy.deepcopy(old_spec['explicit_transport_bound_delta']['proof_guards'])},
 'input_pins':{name:identity(value) for name,value in inputs.items()},
}
spec_text = js(spec)
# Prefix cardinality is context-specific; do not globally map the numeral8.
prefix_edits = {
 'acceptance["accepted_ordinals"] == [637, 638, 639, 640, 641, 642, 643, 644]':'acceptance["accepted_ordinals"] == [645]',
 'len(originals) == 8':'len(originals) == 1',
 '[row["position"] for row in originals] == [1, 2, 3, 4, 5, 6, 7, 8]':'[row["position"] for row in originals] == [1]',
 'plan["targets"][:8]':'plan["targets"][:1]',
 'acceptance["failed_target"]["position"] == 9':'acceptance["failed_target"]["position"] == 2',
 '"ORIGINAL632_ACCEPTED_PREFIX_TARGET": 8':'"ORIGINAL632_ACCEPTED_PREFIX_TARGET": 1',
}
source = old_source
for before,after in prefix_edits.items():
    require(before in source,'Context literal exists: '+before)
    source = source.replace(before,after)
strings = {
 'p196_native632_two_late_zero_remaining':'p196_native633_phase40_sources_remaining',
 'p196_native632_original631_copy301':'p196_native633_original632_copy309',
 'P196_Original632_52023951421.zip':DOWNLOAD_NAME,
 'prior_selected301_pairs':'prior_selected309_pairs','prior_copy631_spec':'prior_copy632_spec',
 'ORIGINAL632_SELECTED301_INPUT':'ORIGINAL633_SELECTED309_INPUT',
 'ORIGINAL632_ACCEPTED_PREFIX_TARGET':'ORIGINAL633_ACCEPTED_PREFIX_TARGET',
 'selected309':'selected310','Selected309':'Selected310','SELECTED309':'SELECTED310','Exact309':'Exact310',
 'prior301':'prior309','copy632':'copy633','core644':'core645',
 'original632':'original633','Original632':'Original633','ORIGINAL632':'ORIGINAL633',
 'original631':'original632','Original631':'Original632','ORIGINAL631':'ORIGINAL632',
 'Original17 plan scope':'Original9 plan scope',
 'ACCEPTED_EXACT_EIGHT_ORIGINAL_PREFIX_BATCH_FAILED':'ACCEPTED_EXACT_ONE_ORIGINAL_PREFIX_BATCH_FAILED',
 'Exact eight appended tuples':'Exact one appended tuple',
 old_spec['authority']['core_sha256']:CORE_SHA,
 identity(old_spec_text)['sha256']:identity(spec_text)['sha256'],
 old_spec['artifact']['sha256']:ARTIFACT_SHA,old_spec['original']['head']:ORIGINAL_HEAD,
}
numbers = {
 17941591868:ARTIFACT_ID,997355313:ARTIFACT_BYTES,52023951421:ORIGINAL_RUN,160854501706:ORIGINAL_JOB,
 636:644,644:645,301:309,309:310,618:620,619:621,
 203501013:225087055,225087055:PAIR_BYTES,785503633:TOTAL_BYTES,17:9,84:44,
}
source = integer_map(literal_map(source,strings),numbers)
require('core["pairs"][644:645]' in source and 'ordinal == 644 + origin["position"]' in source,'Exact accepted645 tuple')
for literal in ['RUNTIME_SUFFIX = "'+RUNTIME_SUFFIX+'"','MAIN_ROOT = "'+MAIN_ROOT+'"',
                'download = work / "'+DOWNLOAD_NAME+'"','plan["providers"][0]["id"] == "original632"']:
    require(literal in source,'Exact historical token: '+literal)
for name,value in inputs.items(): put('provider/'+name,value)
put('provider/copy633_spec.json',spec_text)
put('provider/copy_original633_selected310.py',source)
put('provider/source_delta.json',{
 'schema':'p196-native634-provider-whole-line-delta/v1','status':'INACTIVE_STATIC_PREPARATION_ONLY',
 'baseline':{'commit':ORIGINAL_HEAD,'source':identity(old_source)},'current':identity(source),
 'line_inverse':line_inverse(old_source,source),'context_specific_one_prefix_edits':prefix_edits,
 'actual_changes':'Current645 authority and one exact accepted original633 prefix input;310 selection, original633 artifact/layout, artifact-specific transport bounds and custody labels. Whole-batch False stays literal; copy/native control flow is unchanged.',
 'unchanged_utility_names':['require','sha','encoded','file_sha','canonical_local','member_name','read_pinned_json','safe_error'],
 'runtime_source_suffix_is_historical_literal':RUNTIME_SUFFIX,'subject_execution':False})
put('provider/README.md','# Original633 selected310 byte provider\n\nInactive copy-only preparation for one exact original633 artifact. Restore310 accepted645 source/object pairs and one unchanged runtime ZIP, opening only621 selected bodies. Enclosing and total-expanded limits are1019885159 bytes. Prefix/CRC discovery remains deferred to the authorized copy. No original log, nested enclosing archive, accepted proof or subject process was executed during preparation.\n')
print(js({'provider':identity(source),'spec':identity(spec_text),'selection':identity(inputs['selected310_pairs.json']),
          'changed_lines':len(line_inverse(old_source,source)['edits']),'pairs':310,'proof_bytes':PAIR_BYTES,'total_bytes':TOTAL_BYTES}))
