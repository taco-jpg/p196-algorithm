"""Author inactive original631 byte-provider delta; no subject execution."""
from common import *
old_spec_text=text(OLD/'provider/copy630_spec.json');old_spec=json.loads(old_spec_text)
old_source=text(OLD/'provider/copy_original630_selected300.py')
inputs={
 'core636.json':CORE_TEXT,
 'original631_acceptance.json':ACCEPTANCE_TEXT,
 'retained_artifact_metadata.json':text(INTAKE/'artifacts_api.json'),
 'original631_target_plan.json':OLD_PLAN_TEXT,
 'prior_selected300_pairs.json':OLD_SELECTED_TEXT,
 'prior_copy630_spec.json':old_spec_text,
 'selected301_pairs.json':js(SELECTED),
 'historical_inventory_downloader.py':text(OLD/'controls/historical_inventory_downloader.py'),
 'evidence/original_workflow.yml.txt':text(OLD/'controls/workflow.template.yml.txt'),
 'evidence/original_run_new_targets.py.txt':text(OLD/'controls/run_new_targets.py'),
 'evidence/original_restore_runtime36.py.txt':text(OLD/'controls/restore_runtime36.py'),
 'evidence/original_candidate_binding.json':CANDIDATE_TEXT,
 'history/copy_original630_selected300.py':old_source,
 'adopted_peers/native631_cap_full_review.json':text(BASE/'native631_cap_peer/review.json'),
 'adopted_peers/native631_root_gate.json':js(CANDIDATE['root_static_report']),
 'root_authority/ROOT_SCOPE.json':SCOPE_TEXT,
 'root_authority/accepted301_closure.json':CLOSURE_TEXT,
}
authorization={'schema':'p196-original631-exact-transport-authorization/v1','status':'INACTIVE_PREPARATION_ONLY_ROOT_ACTIVATION_REQUIRED','authority':'Root authorized fixed native632 continuation using exact original631 bytes. Preserve the artifact-specific enclosing-size expansion rule, all member/type/path/copy checks and native guards. No current acquisition or execution.','artifact_id':ARTIFACT_ID,'artifact_bytes':ARTIFACT_BYTES,'artifact_sha256':ARTIFACT_SHA,'max_expanded_member_bytes':ARTIFACT_BYTES,'max_members':10000,'proof_member_max_bytes':67108864,'selected_pairs':301,'selected_pair_bytes':PAIR_BYTES,'selected_member_bodies':603,'selected_total_bytes':TOTAL_BYTES,'proof_guards_unchanged':OLD_PLAN['resources'],'upload_only_rule':'Advance only the existing exact enclosing-ZIP exclusion to the new provider destination; retain copied inputs, runtime ZIP, controls, complete and partial evidence. No deletion.'}
inputs['transport_bound_authorization.json']=js(authorization)
artifact=json.loads(inputs['retained_artifact_metadata.json'])['artifacts'][0]
require(artifact==SCOPE['original_artifact'] and artifact['id']==ARTIFACT_ID and artifact['size_in_bytes']==ARTIFACT_BYTES and artifact['digest']=='sha256:'+ARTIFACT_SHA,'Exact original631 artifact')
runtime=copy.deepcopy(old_spec['auxiliary_runtime_archive'])
runtime['archive_suffix']=RUNTIME_SUFFIX;runtime['original_absolute_path']='/home/runner/work/_temp/'+RUNTIME_SUFFIX
spec={
 'schema':'p196-original631-selected301-byte-provider-spec/v1','status':'INACTIVE_METADATA_ONLY_NOT_EXECUTED',
 'artifact':{'id':ARTIFACT_ID,'size_in_bytes':ARTIFACT_BYTES,'sha256':ARTIFACT_SHA,'workflow_run':artifact['workflow_run']},
 'authority':{'accepted_count':636,'core_sha256':CORE_SHA,'accepted_publication':AUTHORITY_COMMIT},
 'original':{'run':ORIGINAL_RUN,'job':ORIGINAL_JOB,'attempt':1,'head':ORIGINAL_HEAD,'tree':ACTUAL['tree'],'original_log_acquisition':'PERMANENTLY_CLOSED_NOT_READ_BY_PROVIDER','acceptance_sha256':identity(ACCEPTANCE_TEXT)['sha256'],'successful_prefix_ordinals':[636],'failed_target_position':2,'no_failed_target_object_selected':True},
 'selected_pairs':301,'selected_source_object_members':602,'selected_pair_bytes':PAIR_BYTES,
 'selected_manifest':{'path':'selected301_pairs.json',**identity(inputs['selected301_pairs.json'])},
 'selected_groups':{'ORIGINAL631_SELECTED300_INPUT':300,'ORIGINAL631_ACCEPTED_PREFIX_TARGET':1},
 'auxiliary_runtime_archive':runtime,'selected_total_bytes':TOTAL_BYTES,'opened_member_body_limit':603,
 'member_identity':{**copy.deepcopy(old_spec['member_identity']),'reviewed_work_roots':[MAIN_ROOT,RUNTIME_SUFFIX.rsplit('/',1)[0]],'scope':'Only602 exact accepted source/object bodies and one saved runtime ZIP body may be opened. No original log or other nested archive body is opened.'},
 'guards':{**copy.deepcopy(old_spec['guards']),'max_archive_expanded_bytes':ARTIFACT_BYTES,'transport_disk_free_minimum_bytes':MINIMUM_FREE},
 'explicit_transport_bound_delta':{'prior_provider_sha256':identity(old_source)['sha256'],'prior_expanded_bytes':old_spec['guards']['max_archive_expanded_bytes'],'new_expanded_bytes':ARTIFACT_BYTES,'new_bound_equals_exact_enclosing_artifact_bytes':True,'executed_upload_compression_level':0,'authority':authorization['authority'],'authorization_file':'transport_bound_authorization.json','excluded_enclosing_original630_zip':{'archive_suffix':'p196_native631_original630_copy300/P196_Original630_52016707711.zip','expected_bytes':961084896,'excluded_by_executed_upload':True,'body_open_or_extraction_allowed':False},'proof_guards':copy.deepcopy(old_spec['explicit_transport_bound_delta']['proof_guards'])},
 'input_pins':{n:identity(v) for n,v in inputs.items()},
}
spec_text=js(spec)
strings={
 'p196_native630_prefix_ports_remaining':'p196_native631_two_zero_following_remaining',
 'p196_native630_original629_copy294':'p196_native631_original630_copy300',
 'P196_Original630_52016707711.zip':DOWNLOAD_NAME,
 'prior_selected294_pairs':'prior_selected300_pairs','prior_copy629_spec':'prior_copy630_spec',
 'ORIGINAL630_SELECTED294_INPUT':'ORIGINAL631_SELECTED300_INPUT',
 'ORIGINAL630_ACCEPTED_PREFIX_TARGET':'ORIGINAL631_ACCEPTED_PREFIX_TARGET',
 'selected300':'selected301','Selected300':'Selected301','SELECTED300':'SELECTED301','Exact300':'Exact301',
 'prior294':'prior300','copy630':'copy631','core635':'core636',
 'original630':'original631','Original630':'Original631','ORIGINAL630':'ORIGINAL631',
 'original629':'original630','Original629':'Original630','ORIGINAL629':'ORIGINAL630',
 'Original24 plan scope':'Original18 plan scope',
 'ACCEPTED_EXACT_SIX_ORIGINAL_PREFIX_BATCH_FAILED':'ACCEPTED_EXACT_ONE_ORIGINAL_PREFIX_BATCH_FAILED',
 'Exact six appended tuples':'Exact one appended tuple',
 old_spec['authority']['core_sha256']:CORE_SHA,identity(old_spec_text)['sha256']:identity(spec_text)['sha256'],old_spec['artifact']['sha256']:ARTIFACT_SHA,old_spec['original']['head']:ORIGINAL_HEAD,
}
numbers={17939186893:ARTIFACT_ID,961084896:ARTIFACT_BYTES,52016707711:ORIGINAL_RUN,160831334931:ORIGINAL_JOB,635:636,629:635,294:300,300:301,600:602,601:603,189866654:202850250,202850250:PAIR_BYTES,763266828:TOTAL_BYTES,24:18,103:88}
source=integer_map(literal_map(old_source,strings),numbers)
changes={
 'acceptance["accepted_ordinals"] == [630, 631, 632, 633, 634, 636]':'acceptance["accepted_ordinals"] == [636]',
 'acceptance["whole_batch_acceptance"] is None':'acceptance["whole_batch_acceptance"] is False',
 'len(originals) == 6':'len(originals) == 1',
 '[row["position"] for row in originals] == [1, 2, 3, 4, 5, 6]':'[row["position"] for row in originals] == [1]',
 'plan["targets"][:6]':'plan["targets"][:1]',
 'acceptance["failed_target"]["position"] == 7':'acceptance["failed_target"]["position"] == 2',
 '"ORIGINAL631_ACCEPTED_PREFIX_TARGET": 6':'"ORIGINAL631_ACCEPTED_PREFIX_TARGET": 1',
}
for before,after in changes.items():
 require(before in source,'Context-specific edit:'+before)
 source=source.replace(before,after)
require('core["pairs"][635:636]' in source and 'ordinal == 635 + origin["position"]' in source,'One exact636 tuple')
for literal in ['RUNTIME_SUFFIX = "'+RUNTIME_SUFFIX+'"','MAIN_ROOT = "'+MAIN_ROOT+'"','download = work / "'+DOWNLOAD_NAME+'"','plan["providers"][0]["id"] == "original630"']:
 require(literal in source,'Exact historical token:'+literal)
for n,v in inputs.items():put('provider/'+n,v)
put('provider/copy631_spec.json',spec_text)
put('provider/copy_original631_selected301.py',source)
put('provider/source_delta.json',{'schema':'p196-native632-provider-whole-line-delta/v1','status':'INACTIVE_STATIC_PREPARATION_ONLY','baseline':{'commit':ORIGINAL_HEAD,'source':identity(old_source)},'current':identity(source),'line_inverse':line_inverse(old_source,source),'context_specific_one_prefix_edits':changes,'actual_changes':'Current636 and exact one accepted original631 prefix input,301 selection, original631 artifact/layout, artifact-specific transport bounds and custody labels. Explicit whole_batch_acceptance=False matches the new Root receipt, replacing the old None expectation without accepting a successful whole batch. Native/copy control flow unchanged.','unchanged_utility_names':['require','sha','encoded','file_sha','canonical_local','member_name','read_pinned_json','safe_error'],'runtime_source_suffix_is_historical_literal':RUNTIME_SUFFIX,'subject_execution':False})
put('provider/README.md','# Original631 selected301 byte provider\n\nInactive copy-only preparation for one exact original631 artifact. Restore301 accepted636 source/object pairs and one unchanged runtime ZIP, opening only603 selected bodies. Enclosing and total-expanded limits are974848941 bytes. Prefix/CRC discovery remains deferred to the authorized copy. No original log, nested enclosing archive, accepted proof or subject process was executed during preparation.\n')
print(js({'provider':identity(source),'spec':identity(spec_text),'selection':identity(inputs['selected301_pairs.json']),'changed_lines':len(line_inverse(old_source,source)['edits']),'pairs':301,'proof_bytes':PAIR_BYTES,'total_bytes':TOTAL_BYTES}))
