"""Generate an inactive byte-copy successor from exact executed628 metadata."""
from common import *
old_spec_text=text(OLD/'provider/copy627_spec.json'); old_spec=json.loads(old_spec_text)
old_source=text(OLD/'provider/copy_original627_selected292.py')
require(identity(old_source)['sha256']=='184ab6964a9a83a782395a71ee6b616c16f05292583175c3026951678c6e80e6','Executed628 provider')
inputs={
 'core628.json':CORE_TEXT,'original628_acceptance.json':ACCEPTANCE_TEXT,
 'retained_artifact_metadata.json':text(INTAKE/'artifact_metadata.json'),
 'original628_target_plan.json':OLD_PLAN_TEXT,
 'prior_selected292_pairs.json':OLD_SELECTED_TEXT,'prior_copy627_spec.json':old_spec_text,
 'selected293_pairs.json':js(SELECTED),
 'historical_inventory_downloader.py':text(OLD/'controls/historical_inventory_downloader.py'),
 'evidence/original_workflow.yml.txt':text(OLD/'controls/workflow.template.yml.txt'),
 'evidence/original_run_new_targets.py.txt':text(OLD/'controls/run_new_targets.py'),
 'evidence/original_restore_runtime36.py.txt':text(OLD/'controls/restore_runtime36.py'),
 'evidence/original_candidate_binding.json':text(INTAKE/'root_candidate_binding.json'),
 'history/copy_original627_selected292.py':old_source,
 'adopted_peers/native628_cap_full_review.json':text(BASE/'native628_cap_peer/review.json'),
 'adopted_peers/native628_cap_full_binding.json':text(BASE/'native628_cap_peer/LOCAL_BINDING.json'),
 'root_authority/ROOT_SCOPE.json':SCOPE_TEXT,
 'root_authority/accepted293_closure.json':CLOSURE_TEXT}
authorization={
 'schema':'p196-original628-exact-transport-authorization/v1',
 'status':'INACTIVE_PREPARATION_ONLY_ROOT_ACTIVATION_REQUIRED',
 'authority':'Root fixed native629 scope authorizes preparation for this exact original628 artifact and enclosing-size expanded-member bound. No current download, provider, native, original-log or ref action.',
 'artifact_id':ARTIFACT_ID,'artifact_bytes':ARTIFACT_BYTES,'artifact_sha256':ARTIFACT_SHA,
 'max_expanded_member_bytes':ARTIFACT_BYTES,'max_members':10000,'proof_member_max_bytes':67108864,
 'selected_pairs':293,'selected_pair_bytes':PAIR_BYTES,'selected_member_bodies':587,'selected_total_bytes':TOTAL_BYTES,
 'proof_guards_unchanged':OLD_PLAN['resources'],
 'upload_only_rule':'Continue the executed single exact enclosing-ZIP upload exclusion at the new provider destination. No deletion; copied inputs, runtime ZIP, controls and all original evidence remain.'}
inputs['transport_bound_authorization.json']=js(authorization)
artifact=json.loads(inputs['retained_artifact_metadata.json'])['artifacts'][0]
require(artifact['id']==ARTIFACT_ID and artifact['size_in_bytes']==ARTIFACT_BYTES and artifact['digest']=='sha256:'+ARTIFACT_SHA,'Original628 artifact metadata')
runtime=copy.deepcopy(old_spec['auxiliary_runtime_archive'])
runtime['archive_suffix']=RUNTIME_SUFFIX
runtime['original_absolute_path']='/home/runner/work/_temp/'+RUNTIME_SUFFIX
spec={
 'schema':'p196-original628-selected293-byte-provider-spec/v1','status':'INACTIVE_METADATA_ONLY_NOT_EXECUTED',
 'artifact':{'id':ARTIFACT_ID,'size_in_bytes':ARTIFACT_BYTES,'sha256':ARTIFACT_SHA,'workflow_run':artifact['workflow_run']},
 'authority':{'accepted_count':628,'core_sha256':CORE_SHA,'accepted_publication':AUTHORITY_COMMIT},
 'original':{'run':ORIGINAL_RUN,'job':ORIGINAL_JOB,'attempt':1,'head':ORIGINAL_HEAD,'tree':CANDIDATE['tree'],'original_log_acquisition':'PERMANENTLY_CLOSED_NOT_READ_BY_PROVIDER','acceptance_sha256':identity(ACCEPTANCE_TEXT)['sha256'],'successful_prefix_ordinals':[628],'failed_target_position':2,'no_failed_target_object_selected':True},
 'selected_pairs':293,'selected_source_object_members':586,'selected_pair_bytes':PAIR_BYTES,
 'selected_manifest':{'path':'selected293_pairs.json',**identity(inputs['selected293_pairs.json'])},
 'selected_groups':{'ORIGINAL628_SELECTED292_INPUT':292,'ORIGINAL628_ACCEPTED_PREFIX_TARGET':1},
 'auxiliary_runtime_archive':runtime,'selected_total_bytes':TOTAL_BYTES,'opened_member_body_limit':587,
 'member_identity':{**copy.deepcopy(old_spec['member_identity']),'reviewed_work_roots':[MAIN_ROOT,RUNTIME_SUFFIX.rsplit('/',1)[0]],'scope':'Only the fixed586 accepted source/object bodies and one exact saved runtime ZIP body may be opened. No original log or other nested archive body is opened.'},
 'guards':{**copy.deepcopy(old_spec['guards']),'max_archive_expanded_bytes':ARTIFACT_BYTES,'transport_disk_free_minimum_bytes':SCOPE['minimum_disk_free']},
 'explicit_transport_bound_delta':{'prior_provider_sha256':identity(old_source)['sha256'],'prior_expanded_bytes':old_spec['guards']['max_archive_expanded_bytes'],'new_expanded_bytes':ARTIFACT_BYTES,'new_bound_equals_exact_enclosing_artifact_bytes':True,'executed_upload_compression_level':0,'authority':authorization['authority'],'authorization_file':'transport_bound_authorization.json','excluded_enclosing_original627_zip':{'archive_suffix':'p196_native628_original627_copy292/P196_Original627_52000184635.zip','expected_bytes':4794640486,'excluded_by_executed_upload':True,'body_open_or_extraction_allowed':False},'proof_guards':copy.deepcopy(old_spec['explicit_transport_bound_delta']['proof_guards'])},
 'input_pins':{name:identity(value) for name,value in inputs.items()}}
spec_text=js(spec)
strings={
 'p196_native627_trailing_pairs_remaining':'p196_native628_target_pairs_remaining',
 'p196_native627_original624_copy291':'p196_native628_original627_copy292',
 'P196_Original627_52000184635.zip':DOWNLOAD_NAME,
 'prior_selected291_pairs':'prior_selected292_pairs','prior_copy624_spec':'prior_copy627_spec',
 'ORIGINAL627_SELECTED291_INPUT':'ORIGINAL628_SELECTED292_INPUT',
 'ORIGINAL627_ACCEPTED_PREFIX_TARGET':'ORIGINAL628_ACCEPTED_PREFIX_TARGET',
 'selected292':'selected293','Selected292':'Selected293','SELECTED292':'SELECTED293','Exact292':'Exact293',
 'prior291':'prior292','copy627':'copy628','core627':'core628',
 'original627':'original628','Original627':'Original628','ORIGINAL627':'ORIGINAL628',
 'original624':'original627','Original624':'Original627','ORIGINAL624':'ORIGINAL627',
 'Original27 plan scope':'Original26 plan scope',
 old_spec['authority']['core_sha256']:CORE_SHA,
 identity(old_spec_text)['sha256']:identity(spec_text)['sha256'],
 old_spec['artifact']['sha256']:ARTIFACT_SHA,
 old_spec['original']['head']:ORIGINAL_HEAD}
source=literal_map(old_source,strings)
source=integer_map(source,{17931748875:ARTIFACT_ID,4794640486:ARTIFACT_BYTES,52000184635:ORIGINAL_RUN,160778344100:ORIGINAL_JOB,627:628,626:627,291:292,292:293,584:586,585:587,180314958:181483281,181483281:PAIR_BYTES,741899859:TOTAL_BYTES,27:26,109:107})
require('"ORIGINAL628_SELECTED292_INPUT": 292, "ORIGINAL628_ACCEPTED_PREFIX_TARGET": 1' in source,'Exact292 plus one provenance')
require('acceptance["accepted_ordinals"] == [628]' in source and 'core["pairs"][627:628]' in source,'One new accepted628 tuple')
for literal in ['RUNTIME_SUFFIX = "'+RUNTIME_SUFFIX+'"','MAIN_ROOT = "'+MAIN_ROOT+'"','download = work / "'+DOWNLOAD_NAME+'"']:
 require(literal in source,'Exact runtime/root/download token')
for name,value in inputs.items(): put('provider/'+name,value)
put('provider/copy628_spec.json',spec_text)
put('provider/copy_original628_selected293.py',source)
put('provider/source_delta.json',{'schema':'p196-native629-provider-whole-line-delta/v1','status':'INACTIVE_STATIC_PREPARATION_ONLY','baseline':{'commit':ORIGINAL_HEAD,'source':identity(old_source)},'current':identity(source),'line_inverse':line_inverse(old_source,source),'actual_changes':'Only exact accepted628 authority, one accepted prefix input,293 selection, original628 artifact/layout, explicit smaller transport bound and matching custody labels. Downloader, canonical paths, type checks, suffix discovery, hashes, copies and failure behavior remain literal.','unchanged_utility_names':['require','sha','encoded','file_sha','canonical_local','member_name','read_pinned_json','safe_error'],'runtime_source_suffix_is_historical_literal':RUNTIME_SUFFIX,'subject_execution':False})
put('provider/README.md','# Original628 selected293 byte provider\n\nInactive copy-only preparation for the exact original628 artifact. Restore293 accepted628 source/object pairs and the exact saved runtime ZIP; open only587 selected bodies. Original logs remain closed. The enclosing ZIP is authenticated once under an exact934934469-byte enclosing/expanded bound. Discovery of the common member prefix and CRCs remains deferred to the authorized copy. No provider or proof process has run during preparation.\n')
print(js({'provider':identity(source),'spec':identity(spec_text),'selection':identity(inputs['selected293_pairs.json']),'changed_lines':len(line_inverse(old_source,source)['edits']),'pairs':293,'proof_bytes':PAIR_BYTES,'total_bytes':TOTAL_BYTES}))
