"""Generate inactive native633 controls from the actual executed632 bytes."""
from common import *
provider_root = ROOT / 'provider'
spec_text = text(provider_root / 'copy632_spec.json'); spec = json.loads(spec_text)
provider_source = text(provider_root / 'copy_original632_selected309.py'); provider_pin = identity(provider_source)
files = {n: text(OLD/'controls'/n) for n in ['action_pins.json','historical_inventory_downloader.py','install_runtime36.py','trusted_build.py','validate_static.py']}
for index, target in enumerate(TARGETS):
    value = REPAIR if index == 0 else text(OLD/'controls'/target['source_file'])
    require(identity(value)['sha256'] == target['source_sha256'] and len(value.encode()) == target['source_bytes'], 'Fixed target source')
    files[target['source_file']] = value
files['adopted_peers/native632_cap_full_review.json'] = text(BASE/'native632_cap_peer/review.json')
files['adopted_peers/native632_root_gate.json'] = text(BASE/'native632_root_peer/review.json')
files['adopted_peers/target_01_prior_env463.json'] = text(REPAIR_DIR/'author_packet/adopted_peers/original_ca075_env463.json')
if REPAIR_PEER:
    files['adopted_peers/target_01_repair_cap_peer.json'] = text(BASE/REPAIR_PEER['report_relative'])
    files['adopted_peers/target_01_repair_cap_binding.json'] = text(BASE/REPAIR_PEER['binding_relative'])
files['core644.json'] = CORE_TEXT
files['adopted_authority/current_native_acceptance.json'] = ACCEPTANCE_TEXT
files['accepted309_closure.json'] = CLOSURE_TEXT
files['root_authority/ROOT_SCOPE.json'] = SCOPE_TEXT
closure_pin = identity(CLOSURE_TEXT)
files['source_selection.json'] = js({'schema':'p196-native633-fixed-source-selection/v1','current_accepted_count':644,'source_native_status':'PENDING_NEW_ORIGINAL','final_target':TARGETS[-1]['module'],'target_count':9,'expected_audits':44,'source_bytes':89065,'accepted_input_count':309,'ordered_targets':TARGETS,'selection':'Repaired old632 target9 followed by literal old632 targets10-17.','additional_research_targets':0})
catalog = {'schema':'p196-native633-single-provider-catalog/v1','historical_provider_authorities':{'original632':644},'current_tuple_authority':{'accepted_count':644,'core_sha256':CORE_SHA},'union_pairs':309,'selected_pairs':309,'excluded_superset_modules':[],'providers':{'original632':SELECTED}}
files['provider_catalog.json'] = js(catalog); catalog_pin = identity(files['provider_catalog.json'])
input_names = sorted([*spec['input_pins'],'copy632_spec.json','copy_original632_selected309.py'])
input_manifest = {'schema':'p196-native633-provider-input-manifest/v1','provider':'original632','packet_directory':PROVIDER_PREFIX,'files':[{'path':n,**identity(text(provider_root/n))} for n in input_names],'python_asts':['copy_original632_selected309.py','historical_inventory_downloader.py'],'subject_imports_or_execution':False}
files['provider_inputs/original632.json'] = js(input_manifest); input_pin = identity(files['provider_inputs/original632.json'])
receipt = {'schema':'p196-original632-selected309-byte-copy-receipt/v1','status':'PASS_BYTE_COPY_ORIGINAL632_SELECTED309_AND_RUNTIME_ONLY','provider_authority_count':644,'artifact_id':ARTIFACT_ID,'artifact_run_id':ORIGINAL_RUN,'artifact_head':ORIGINAL_HEAD,'expected_zip_sha256':ARTIFACT_SHA,'actual_zip_sha256':ARTIFACT_SHA,'expected_zip_bytes':ARTIFACT_BYTES,'core644_sha256':CORE_SHA,'copy_spec_sha256':identity(spec_text)['sha256'],'historical_downloader_sha256':identity(files['historical_inventory_downloader.py'])['sha256'],'download_attempts':1,'download_status':'DOWNLOADED_EXACT_ZIP','copied_pairs':309,'copied_source_files':309,'copied_object_files':309,'copied_runtime_archives':1,'selected_pair_bytes':PAIR_BYTES,'selected_bytes':TOTAL_BYTES,'opened_archive_member_bodies':619,'archive_prefix_previously_observed':False,'new_acceptance_claim':False,'original632_gate_or_intake_reexecuted':False,'ready_for_new_proof_gate':False,'prior_authority_reused_without_reassessment':True}
plan = copy.deepcopy(OLD_PLAN)
plan.update(schema='p196-native633-ordered-new-target-plan/v1',status='INACTIVE_FIXED9_ROOT_REVIEW_AND_ACTIVATION_REQUIRED',accepted_catalog_unchanged=644,targets=TARGETS)
plan['authority'] = {'core_sha256':CORE_SHA,'core_git_blob':identity(CORE_TEXT)['git_blob'],'core_file_in_packet':'core644.json','closure_file':'accepted309_closure.json','closure_git_blob':closure_pin['git_blob'],'closure_sha256':closure_pin['sha256'],'closure_original_context':644,'current644_tuple_identity_verified':True,'accepted_pairs':309,'maximum_ordinal':644,'current_native_acceptance_commit':AUTHORITY_COMMIT,'current_native_acceptance_file':'adopted_authority/current_native_acceptance.json','current_native_acceptance_sha256':identity(ACCEPTANCE_TEXT)['sha256'],'current_assessment_reexecuted':False}
prior_peer = {'path':'adopted_peers/native632_cap_full_review.json',**identity(files['adopted_peers/native632_cap_full_review.json']),'checks':2854,'full_code_path_findings':24,'executed_baseline':True,'complete_report_read':True,'root_gate':{'path':'adopted_peers/native632_root_gate.json',**identity(files['adopted_peers/native632_root_gate.json']),'checks':1702,'adopted_unchanged':True}}
plan['providers'] = [{'id':'original632','packet_directory':PROVIDER_PREFIX,'commit':None,'script':'copy_original632_selected309.py','script_sha256':provider_pin['sha256'],'receipt_file':'copy632_receipt.json','members_file':'selected309_members.json','members_sha256_field':'selected309_manifest_sha256','pairs':309,'bytes':PAIR_BYTES,'runtime_archive':spec['auxiliary_runtime_archive'],'receipt_expected':receipt,'zero_counters':copy.deepcopy(OLD_PLAN['providers'][0]['zero_counters']),'input_manifest_file':'provider_inputs/original632.json','input_manifest_sha256':input_pin['sha256'],'peer':{'status':'INDEPENDENT_CURRENT_DELTA_REVIEW_REQUIRED_BEFORE_ROOT_ACTIVATION','prior_full_native632_cap_peer':prior_peer,'prior_source_preserved':True,'current_subject_review_recorded_outside_executable_plan':True},'source_identity':{**provider_pin,'publication':'INACTIVE_LOCAL_PACKET_ROOT_PUBLICATION_PENDING'}}]
plan['provider_catalog'] = {'file':'provider_catalog.json','sha256':catalog_pin['sha256'],'pairs':309,'selected_pairs':309,'excluded_pairs':0,'selected_bytes':PAIR_BYTES,'all_provider_output_bytes':TOTAL_BYTES,'coverage':{'original632':{'available':309,'selected':309,'pair_bytes':PAIR_BYTES,'runtime_zip_bytes':RUNTIME_BYTES}},'selection_rule':'Exactly309 accepted644 tuples: all old301 plus the eight accepted original632 prefix results. Runtime ZIP is separate and never a Lean target.'}
transport = {'kind':'ORIGINAL632_PROVIDER_SAVED_RUNTIME_ZIP','provider_id':'original632','archive_relative':'runtime/P196_Completion36_Runtime_51818078399.zip','transport_artifact_id':ARTIFACT_ID,'transport_zip_sha256':ARTIFACT_SHA,'additional_downloads':0}
plan['runtime']['transport'] = transport
plan['builder']['invocation_count'] = 9
plan['builder']['invocation_scope'] = 'Each of9 new targets once: repaired old632 target9 then literal old10-17. Stop on first failed or incomplete original.'
plan['paths'] = {'base_environment':'RUNNER_TEMP','preflight_work_child':'p196_native633_preflight','provider_work_children':{'original632':NEW_PROVIDER_WORK},'runtime_work_child':'p196_native633_runtime36_restore','new_target_work_child':NEW_TARGET_WORK,'accepted_staging':'lean','fresh_each':True,'separate_provider_roots':True}
plan['activation_branch'] = BRANCH
plan['result_rules'] = [
 'Copy only618 accepted source/object bodies plus pinned runtime ZIP from original632. Original logs remain permanently closed.',
 'Stage exact309 accepted inputs. Never pass an accepted module as a compiler/checker target.',
 'Run repaired74f5 then literal old632 targets10-17 once, with original compile, same-object checker and44 audits.',
 'Preserve receipts, snapshots, objects, logs, partial state and successful prefix. Stop at first failure; no retry or catalog append.',
 'Rehash309 inputs,9 sources, tools and predecessors around every target; bind provider receipt,618 files and runtime ZIP before/after.',
 'Project full originals, receipt identities, plan/core/closure/catalog hashes, tools, actual post-binding flags and original_result.json SHA.',
 'Exclude only the exact newly downloaded enclosing original632 ZIP from upload; all copied inputs, runtime ZIP, controls and original evidence remain.',
 'No additional research source, accepted proof replay or global P196 claim.']
plan['reuse_history'] = {'executed_baseline_candidate':ORIGINAL_HEAD,'baseline_plan_sha256':identity(OLD_PLAN_TEXT)['sha256'],'current644_publication':AUTHORITY_COMMIT,'successful_old_prefix_reused_without_replay':list(range(637,645)),'failedca075_preserved':True,'all_resources_literal':True,'independent_source_repair_peer_attached':bool(REPAIR_PEER)}
plan['scope_revision'] = {'old_targets':17,'old_audits':84,'old_inputs':301,'new_targets':9,'new_audits':44,'new_inputs':309,'first_source_replaced':'ca075_to_74f5','old10_to17_target_records_literal':True,'additional_research_sources':0,'proposed_parent':AUTHORITY_COMMIT,'root_scope_file':'root_authority/ROOT_SCOPE.json','root_scope_sha256':identity(SCOPE_TEXT)['sha256']}
require(plan['resources'] == OLD_PLAN['resources'] and plan['acceptance'] == OLD_PLAN['acceptance'], 'Native/acceptance guards literal')
files['target_plan.json'] = js(plan); plan_pin = identity(files['target_plan.json'])
mapping = {identity(OLD_PLAN_TEXT)['sha256']:plan_pin['sha256'],OLD_PLAN['authority']['core_sha256']:CORE_SHA,
 'native632':'native633','original631':'original632','Original631':'Original632','ORIGINAL631':'ORIGINAL632',
 'copy631':'copy632','core636':'core644','selected301':'selected309','Selected301':'Selected309','SELECTED301':'SELECTED309',
 'all301_and17':'all309_and9','all301':'all309','Exact17':'Exact9','exact17':'exact9',
 'Incomplete17':'Incomplete9','PASS_17':'PASS_9','run17':'run9','targets and84':'targets and44'}
numeric = {636:644,301:309,17:9,84:44,602:618,203501013:PAIR_BYTES,17940148702:ARTIFACT_ID}
inverses = {}
for name in ['run_new_targets.py','restore_runtime36.py']:
    before = text(OLD/'controls'/name); after = integer_map(literal_map(before,mapping),numeric)
    files[name] = after; inverses[name] = line_inverse(before,after)
files['runtime_provider_metadata.json'] = js({'schema':'p196-native633-saved-runtime-provider-metadata/v1','runtime':plan['runtime'],'transport':transport,'runtime_sources_unchanged':True,'executed':False})
base_text = text(ROOT_INPUTS/'actual_base65_workflow_inventory.json'); base_inventory = json.loads(base_text)
require(identity(base_text) == ROOT_PINS['files']['actual_base65_workflow_inventory.json'], 'Exact Root actual65 evidence')
require(base_inventory['base_commit'] == AUTHORITY_COMMIT and base_inventory['base_tree'] == AUTHORITY_TREE and len(base_inventory['workflows']) == 65, 'Actual fixed base65')
observed = {r['path']:(r['sha'],r['size']) for r in base_inventory['workflows']}
prior_inventory = read_json(OLD/'controls/inherited64_workflow_inventory.json')
prior = {r['path']:(r['git_blob'],r['bytes']) for r in prior_inventory['files']}
old_workflow = text(OLD/'controls/workflow.template.yml.txt')
old_wf_path = '.github/workflows/ffba-two-late-zero-native632.yml'
expected_base = {**prior,old_wf_path:(identity(old_workflow)['git_blob'],identity(old_workflow)['bytes'])}
require(observed == expected_base and len(prior) == 64, 'Actual65 equals prior64 plus executed632')
require('.github/workflows/ffba-target-pairs-native628.yml' not in observed and WORKFLOW_PATH not in observed, 'No inferred628 or preexisting633')
inventory = {'schema':'p196-native633-inherited-workflow-identity-inventory/v1','commit':AUTHORITY_COMMIT,'tree':AUTHORITY_TREE,'count':65,
 'files':[{'path':r['path'],'git_blob':r['sha'],'bytes':r['size']} for r in base_inventory['workflows']],
 'expected_total_after_one_new633_workflow':66,'full_old_trigger_body_review_claim':False,'final_candidate_review_owner':'Root',
 'current_parent_scope':'Root observed the exact1417e38 tree:65 workflows, including executed632. Preserve these65 files and add only633.',
 'root_actual_observation':{'preparation_path':'root_authority/actual_base65_workflow_inventory.json',**identity(base_text)},
 'raw_root_observation':{'preparation_path':'root_authority/actual_base65_workflow_inventory_raw.json',**ROOT_PINS['files']['actual_base65_workflow_inventory_raw.json']}}
files['inherited65_workflow_inventory.json'] = js(inventory)
files['README.md'] = '# Native633 PhaseFortySources continuation controls\n\nInactive9-target,44-audit continuation with309 exact accepted644 inputs. Only first source changes to74f5: one scalar inference is split into three bounded cases; old632 targets10-17 remain literal. No measured repair performance is claimed. Eight newly accepted prefix objects are restored as inputs without replay.\n\nRoot owns candidate, fresh branch, activation and original intake. All native guards are unchanged. Only the exact enclosing original632 ZIP is excluded from upload; all copied inputs, runtime ZIP and original evidence remain. Actual base65 is bound to Root immutable-tree observation.\n'
for name,value in files.items(): put('controls/'+name,value)
manifest = {'schema':'p196-native633-runtime-controls-manifest/v1','status':'INACTIVE_FIXED9_PROVIDER_AND_CONTROL_REVIEW_REQUIRED',
 'files':[{'path':name,'sha256':identity(value)['sha256'],'bytes':identity(value)['bytes']} for name,value in sorted(files.items())],
 'python_asts':copy.deepcopy(read_json(OLD/'controls/controls_manifest.json')['python_asts']),
 'provider_input_manifests':['provider_inputs/original632.json'],'compiler_calls':0,'checker_calls':0,'provider_calls':0,'ref_actions':0}
manifest_text = js(manifest); put('controls/controls_manifest.json',manifest_text)
workflow_mapping = {'ci/ffba-two-late-zero-repair632-20261223':BRANCH,OLD_CONTROL_PREFIX:CONTROL_PREFIX,OLD_PROVIDER_PREFIX:PROVIDER_PREFIX,
 'p196_native632_two_late_zero_remaining':NEW_TARGET_WORK,'p196_native632_original631_copy301':NEW_PROVIDER_WORK,
 'P196_Original631_52021080606.zip':DOWNLOAD_NAME,'native632':'native633','original631':'original632','copy631':'copy632',
 'selected301':'selected309','exact301':'exact309','Run17':'Run9','two-late-zero':'phase40-sources',
 identity(text(OLD/'controls/controls_manifest.json'))['sha256']:identity(manifest_text)['sha256']}
workflow = literal_map(old_workflow,workflow_mapping)
exclusion = '            !'+'$'+'{{ runner.temp }}/'+NEW_PROVIDER_WORK+'/'+DOWNLOAD_NAME+'\n'
require(workflow.count(exclusion) == 1 and len(re.findall(r'^\s*!',workflow,re.M)) == 1, 'One exact upload exclusion')
put('controls/workflow.template.yml.txt',workflow); inverses['workflow.template.yml.txt'] = line_inverse(old_workflow,workflow)
put('preparation/execution_delta.json',{'schema':'p196-native633-complete-execution-delta/v1','baseline_candidate':ORIGINAL_HEAD,
 'baseline_root_binding':identity(CANDIDATE_TEXT),'files':inverses,
 'unchanged_execution_files':{name:identity(files[name]) for name in ['validate_static.py','trusted_build.py','install_runtime36.py','historical_inventory_downloader.py','action_pins.json']},
 'resources_literal':plan['resources'],'new_behavior':'Metadata-only9/44/309/current644/original632 continuation. Existing exact enclosing-ZIP upload exclusion advances to the new download destination; all copy/native decisions remain literal.','no_current_execution':True})
put('preparation/upload_exclusion.json',{'schema':'p196-native633-single-upload-exclusion/v1','provider_work_child':NEW_PROVIDER_WORK,
 'download_name':DOWNLOAD_NAME,'provider_code_destination':'download = work / "'+DOWNLOAD_NAME+'"','workflow_exact_exclusion_line':exclusion,
 'retained_original_artifact':{'id':ARTIFACT_ID,'bytes':ARTIFACT_BYTES,'sha256':ARTIFACT_SHA},'existing_exclusion_path_updated':True,
 'new_exclusions_added':0,'deletion':False,'input_authentication_changes':False,
 'retained_outputs':['618 accepted source/object files','560416578-byte saved runtime ZIP','all manifests and receipts','full controls and source inputs','new source/object/snapshots','complete and partial original logs/results'],
 'compressed_upload_level_unchanged':0,'include_hidden_unchanged':True,'always_upload_unchanged':True})
put('preparation/current_candidate_parent.json',{'commit':AUTHORITY_COMMIT,'tree':AUTHORITY_TREE,'current_authority':644,'actual_inherited_workflows':65,
 'actual_final_candidate_and_activation_owner':'Root','final_parent_tree_authentication':'ROOT_REQUIRED','source_changes_outside_fixed9':False})
for name in ROOT_PINS['files']:
    put('preparation/root_authority/'+name,text(ROOT_INPUTS/name))
put('preparation/root_authority/ENV_FIXED_INPUT_PINS.json',ROOT_PIN_TEXT)
put('preparation/root_authority/remaining9_accepted309_scope_original.json',INTAKE_SCOPE_TEXT)
put('preparation/root_authority/accepted309_closure.json',CLOSURE_TEXT)
put('preparation/serialization_delta.json',{'schema':'p196-native633-exact-scope-serialization/v1','root_scope':identity(SCOPE_TEXT),
 'original_intake_scope':identity(INTAKE_SCOPE_TEXT),'standalone_closure':identity(CLOSURE_TEXT),
 'closure_pairs_literal':CLOSURE['pairs'] == INTAKE_SCOPE['accepted_closure'],
 'targets_before_repair_literal':INTAKE_SCOPE['targets'] == OLD_PLAN['targets'][8:],
 'target_plan':plan_pin,'only_first_source_and_its_review_replaced':TARGETS[1:] == INTAKE_SCOPE['targets'][1:],
 'explicit_first_repair':identity(REPAIR),'proof_inputs_added':list(range(637,645)),
 'old301_tuples_literal':PAIRS[:-8] == read_json(OLD/'controls/accepted301_closure.json')['pairs']})
print(js({'plan':plan_pin,'manifest':identity(manifest_text),'harness':identity(files['run_new_targets.py']),
 'runtime':identity(files['restore_runtime36.py']),'workflow':identity(workflow),'targets':9,'audits':44,'inputs':309,
 'source_bytes':89065,'repair_peer_attached':bool(REPAIR_PEER)}))
