"""Static exact original630 byte-provider author; no subject execution."""
from common import *
old_spec_text=text(OLD/'provider/copy629_spec.json');old_spec=json.loads(old_spec_text)
old_source=text(OLD/'provider/copy_original629_selected294.py')
root_gate_text=js(CANDIDATE['root_gate'])
inputs={
 'core635.json':CORE_TEXT,
 'original630_acceptance.json':ACCEPTANCE_TEXT,
 'retained_artifact_metadata.json':text(INTAKE/'artifact_metadata.json'),
 'original630_target_plan.json':OLD_PLAN_TEXT,
 'prior_selected294_pairs.json':OLD_SELECTED_TEXT,
 'prior_copy629_spec.json':old_spec_text,
 'selected300_pairs.json':js(SELECTED),
 'historical_inventory_downloader.py':text(OLD/'controls/historical_inventory_downloader.py'),
 'evidence/original_workflow.yml.txt':text(OLD/'controls/workflow.template.yml.txt'),
 'evidence/original_run_new_targets.py.txt':text(OLD/'controls/run_new_targets.py'),
 'evidence/original_restore_runtime36.py.txt':text(OLD/'controls/restore_runtime36.py'),
 'evidence/original_candidate_binding.json':CANDIDATE_TEXT,
 'history/copy_original629_selected294.py':old_source,
 'adopted_peers/native630_cap_full_review.json':text(BASE/'native630_cap_peer/review.json'),
 'adopted_peers/native630_root_gate.json':root_gate_text,
 'root_authority/ROOT_SCOPE.json':SCOPE_TEXT,
 'root_authority/accepted300_closure.json':CLOSURE_TEXT,
}
authorization={'schema':'p196-original630-exact-transport-authorization/v1','status':'INACTIVE_PREPARATION_ONLY_ROOT_ACTIVATION_REQUIRED','authority':'Root authorized fixed native631 continuation and exact original630 artifact byte restoration. Preserve the previously reviewed artifact-specific enclosing-size expansion rule, all member/type/path/copy checks and native resource guards. No current acquisition or execution.','artifact_id':ARTIFACT_ID,'artifact_bytes':ARTIFACT_BYTES,'artifact_sha256':ARTIFACT_SHA,'max_expanded_member_bytes':ARTIFACT_BYTES,'max_members':10000,'proof_member_max_bytes':67108864,'selected_pairs':300,'selected_pair_bytes':PAIR_BYTES,'selected_member_bodies':601,'selected_total_bytes':TOTAL_BYTES,'proof_guards_unchanged':OLD_PLAN['resources'],'upload_only_rule':'Update only the existing exact enclosing-ZIP exclusion to the new provider destination; preserve all copied inputs, runtime ZIP, controls, complete and partial evidence. No deletion.'}
inputs['transport_bound_authorization.json']=js(authorization)
artifact=json.loads(inputs['retained_artifact_metadata.json'])['artifacts'][0]
require(artifact==SCOPE['artifact'] and artifact['id']==ARTIFACT_ID and artifact['size_in_bytes']==ARTIFACT_BYTES and artifact['digest']=='sha256:'+ARTIFACT_SHA,'Exact original630 metadata')
runtime=copy.deepcopy(old_spec['auxiliary_runtime_archive'])
runtime['archive_suffix']=RUNTIME_SUFFIX;runtime['original_absolute_path']='/home/runner/work/_temp/'+RUNTIME_SUFFIX
spec={
 'schema':'p196-original630-selected300-byte-provider-spec/v1','status':'INACTIVE_METADATA_ONLY_NOT_EXECUTED',
 'artifact':{'id':ARTIFACT_ID,'size_in_bytes':ARTIFACT_BYTES,'sha256':ARTIFACT_SHA,'workflow_run':artifact['workflow_run']},
 'authority':{'accepted_count':635,'core_sha256':CORE_SHA,'accepted_publication':AUTHORITY_COMMIT},
 'original':{'run':ORIGINAL_RUN,'job':ORIGINAL_JOB,'attempt':1,'head':ORIGINAL_HEAD,'tree':CANDIDATE['tree'],'original_log_acquisition':'PERMANENTLY_CLOSED_NOT_READ_BY_PROVIDER','acceptance_sha256':identity(ACCEPTANCE_TEXT)['sha256'],'successful_prefix_ordinals':list(range(630,636)),'failed_target_position':7,'no_failed_target_object_selected':True},
 'selected_pairs':300,'selected_source_object_members':600,'selected_pair_bytes':PAIR_BYTES,
 'selected_manifest':{'path':'selected300_pairs.json',**identity(inputs['selected300_pairs.json'])},
 'selected_groups':{'ORIGINAL630_SELECTED294_INPUT':294,'ORIGINAL630_ACCEPTED_PREFIX_TARGET':6},
 'auxiliary_runtime_archive':runtime,'selected_total_bytes':TOTAL_BYTES,'opened_member_body_limit':601,
 'member_identity':{**copy.deepcopy(old_spec['member_identity']),'reviewed_work_roots':[MAIN_ROOT,RUNTIME_SUFFIX.rsplit('/',1)[0]],'scope':'Only600 exact accepted source/object bodies and one saved runtime ZIP body may be opened. No original log or other nested archive body is opened.'},
 'guards':{**copy.deepcopy(old_spec['guards']),'max_archive_expanded_bytes':ARTIFACT_BYTES,'transport_disk_free_minimum_bytes':MINIMUM_FREE},
 'explicit_transport_bound_delta':{'prior_provider_sha256':identity(old_source)['sha256'],'prior_expanded_bytes':old_spec['guards']['max_archive_expanded_bytes'],'new_expanded_bytes':ARTIFACT_BYTES,'new_bound_equals_exact_enclosing_artifact_bytes':True,'executed_upload_compression_level':0,'authority':authorization['authority'],'authorization_file':'transport_bound_authorization.json','excluded_enclosing_original629_zip':{'archive_suffix':'p196_native630_original629_copy294/P196_Original629_52011750824.zip','expected_bytes':943418171,'excluded_by_executed_upload':True,'body_open_or_extraction_allowed':False},'proof_guards':copy.deepcopy(old_spec['explicit_transport_bound_delta']['proof_guards'])},
 'input_pins':{n:identity(v) for n,v in inputs.items()},
}
spec_text=js(spec)
strings={
 'p196_native629_triple_sources_remaining':'p196_native630_prefix_ports_remaining',
 'p196_native629_original628_copy293':'p196_native630_original629_copy294',
 'P196_Original629_52011750824.zip':DOWNLOAD_NAME,
 'prior_selected293_pairs':'prior_selected294_pairs','prior_copy628_spec':'prior_copy629_spec',
 'ORIGINAL629_SELECTED293_INPUT':'ORIGINAL630_SELECTED294_INPUT',
 'ORIGINAL629_ACCEPTED_PREFIX_TARGET':'ORIGINAL630_ACCEPTED_PREFIX_TARGET',
 'selected294':'selected300','Selected294':'Selected300','SELECTED294':'SELECTED300','Exact294':'Exact300',
 'prior293':'prior294','copy629':'copy630','core629':'core635',
 'original629':'original630','Original629':'Original630','ORIGINAL629':'ORIGINAL630',
 'original628':'original629','Original628':'Original629','ORIGINAL628':'ORIGINAL629',
 'Original25 plan scope':'Original24 plan scope',
 'ACCEPTED_EXACT_ONE_ORIGINAL_PREFIX_BATCH_FAILED':'ACCEPTED_EXACT_SIX_ORIGINAL_PREFIX_BATCH_FAILED',
 'Exact one appended tuple':'Exact six appended tuples',
 old_spec['authority']['core_sha256']:CORE_SHA,identity(old_spec_text)['sha256']:identity(spec_text)['sha256'],old_spec['artifact']['sha256']:ARTIFACT_SHA,old_spec['original']['head']:ORIGINAL_HEAD,
}
numbers={17937296310:ARTIFACT_ID,943418171:ARTIFACT_BYTES,52011750824:ORIGINAL_RUN,160815511487:ORIGINAL_JOB,629:635,628:629,293:294,294:300,588:600,589:601,185330882:189866654,189866654:PAIR_BYTES,750283232:TOTAL_BYTES,25:24,105:103}
source=integer_map(literal_map(old_source,strings),numbers)
# Context-specific six-prefix changes. Do not change attempt1 or other one-copy guards.
changes={
 'acceptance["accepted_ordinals"] == [635]':'acceptance["accepted_ordinals"] == [630, 631, 632, 633, 634, 635]',
 'len(originals) == 1':'len(originals) == 6',
 '[row["position"] for row in originals] == [1]':'[row["position"] for row in originals] == [1, 2, 3, 4, 5, 6]',
 'plan["targets"][:1]':'plan["targets"][:6]',
 'acceptance["failed_target"]["position"] == 2':'acceptance["failed_target"]["position"] == 7',
 '"ORIGINAL630_ACCEPTED_PREFIX_TARGET": 1':'"ORIGINAL630_ACCEPTED_PREFIX_TARGET": 6',
}
for before,after in changes.items():
 require(before in source,'Six-prefix edit exists:'+before)
 source=source.replace(before,after)
require('core["pairs"][629:635]' in source and 'ordinal == 629 + origin["position"]' in source,'Six exact635 tuples')
for literal in ['RUNTIME_SUFFIX = "'+RUNTIME_SUFFIX+'"','MAIN_ROOT = "'+MAIN_ROOT+'"','download = work / "'+DOWNLOAD_NAME+'"','plan["providers"][0]["id"] == "original629"']:
 require(literal in source,'Exact historical token:'+literal)
for n,v in inputs.items():put('provider/'+n,v)
put('provider/copy630_spec.json',spec_text)
put('provider/copy_original630_selected300.py',source)
put('provider/source_delta.json',{'schema':'p196-native631-provider-whole-line-delta/v1','status':'INACTIVE_STATIC_PREPARATION_ONLY','baseline':{'commit':ORIGINAL_HEAD,'source':identity(old_source)},'current':identity(source),'line_inverse':line_inverse(old_source,source),'context_specific_six_prefix_edits':changes,'actual_changes':'Exact current635 authority, six accepted original630 prefix inputs,300 selection, original630 artifact and historical layout, explicit enclosing-size transport bound and corresponding custody labels. No native/copy control flow changed; fixed list lengths expand only for the exact six prefix records.','unchanged_utility_names':['require','sha','encoded','file_sha','canonical_local','member_name','read_pinned_json','safe_error'],'runtime_source_suffix_is_historical_literal':RUNTIME_SUFFIX,'subject_execution':False})
put('provider/README.md','# Original630 selected300 byte provider\n\nInactive copy-only preparation for one exact original630 artifact. Restore300 accepted635 source/object pairs and one unchanged saved runtime ZIP, opening only601 selected bodies. The enclosing and total-expanded limits are both961084896 bytes. Prefix/CRC discovery remains deferred to the authorized copy. No original log, nested enclosing archive, accepted proof or subject process was executed during preparation.\n')
print(js({'provider':identity(source),'spec':identity(spec_text),'selection':identity(inputs['selected300_pairs.json']),'changed_lines':len(line_inverse(old_source,source)['edits']),'pairs':300,'proof_bytes':PAIR_BYTES,'total_bytes':TOTAL_BYTES}))
