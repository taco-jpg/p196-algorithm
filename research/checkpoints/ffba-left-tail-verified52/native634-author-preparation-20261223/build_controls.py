"""Generate inactive native634 controls from the actual executed633 bytes."""
from common import *
provider_root = ROOT / 'provider'
spec_text = text(provider_root / 'copy633_spec.json'); spec = json.loads(spec_text)
provider_source = text(provider_root / 'copy_original633_selected310.py'); provider_pin = identity(provider_source)
files = {n: text(OLD/'controls'/n) for n in ['action_pins.json','historical_inventory_downloader.py','install_runtime36.py','trusted_build.py','validate_static.py']}
for index, target in enumerate(TARGETS):
    value = REPAIR if index == 0 else text(OLD/'controls'/target['source_file'])
    require(identity(value)['sha256'] == target['source_sha256'] and len(value.encode()) == target['source_bytes'], 'Fixed target source')
    files[target['source_file']] = value
files['adopted_peers/native633_cap_full_review.json'] = text(BASE/'native633_cap_peer/review.json')
files['adopted_peers/native633_root_gate.json'] = text(BASE/'native633_root_peer/review.json')
files['adopted_peers/target_01_prior_cap318.json'] = text(REPAIR_DIR/'author_packet/adopted_peers/original_pair_cap318.json')
if REPAIR_PEER:
    files['adopted_peers/target_01_repair_cap_peer.json'] = text(BASE/REPAIR_PEER['report_relative'])
    files['adopted_peers/target_01_repair_cap_binding.json'] = text(BASE/REPAIR_PEER['binding_relative'])
files['core645.json'] = CORE_TEXT
files['adopted_authority/current_native_acceptance.json'] = ACCEPTANCE_TEXT
files['accepted310_closure.json'] = CLOSURE_TEXT
files['root_authority/ROOT_SCOPE.json'] = SCOPE_TEXT
closure_pin = identity(CLOSURE_TEXT)
files['source_selection.json'] = js({'schema':'p196-native634-fixed-source-selection/v1','current_accepted_count':645,'source_native_status':'PENDING_NEW_ORIGINAL','final_target':TARGETS[-1]['module'],'target_count':8,'expected_audits':39,'source_bytes':74064,'accepted_input_count':310,'ordered_targets':TARGETS,'selection':'Repaired old633 target2 followed by literal old633 targets3-9.','additional_research_targets':0})
catalog = {'schema':'p196-native634-single-provider-catalog/v1','historical_provider_authorities':{'original633':645},'current_tuple_authority':{'accepted_count':645,'core_sha256':CORE_SHA},'union_pairs':310,'selected_pairs':310,'excluded_superset_modules':[],'providers':{'original633':SELECTED}}
files['provider_catalog.json'] = js(catalog); catalog_pin = identity(files['provider_catalog.json'])
input_names = sorted([*spec['input_pins'],'copy633_spec.json','copy_original633_selected310.py'])
input_manifest = {'schema':'p196-native634-provider-input-manifest/v1','provider':'original633','packet_directory':PROVIDER_PREFIX,'files':[{'path':n,**identity(text(provider_root/n))} for n in input_names],'python_asts':['copy_original633_selected310.py','historical_inventory_downloader.py'],'subject_imports_or_execution':False}
files['provider_inputs/original633.json'] = js(input_manifest); input_pin = identity(files['provider_inputs/original633.json'])
receipt = {'schema':'p196-original633-selected310-byte-copy-receipt/v1','status':'PASS_BYTE_COPY_ORIGINAL633_SELECTED310_AND_RUNTIME_ONLY','provider_authority_count':645,'artifact_id':ARTIFACT_ID,'artifact_run_id':ORIGINAL_RUN,'artifact_head':ORIGINAL_HEAD,'expected_zip_sha256':ARTIFACT_SHA,'actual_zip_sha256':ARTIFACT_SHA,'expected_zip_bytes':ARTIFACT_BYTES,'core645_sha256':CORE_SHA,'copy_spec_sha256':identity(spec_text)['sha256'],'historical_downloader_sha256':identity(files['historical_inventory_downloader.py'])['sha256'],'download_attempts':1,'download_status':'DOWNLOADED_EXACT_ZIP','copied_pairs':310,'copied_source_files':310,'copied_object_files':310,'copied_runtime_archives':1,'selected_pair_bytes':PAIR_BYTES,'selected_bytes':TOTAL_BYTES,'opened_archive_member_bodies':621,'archive_prefix_previously_observed':False,'new_acceptance_claim':False,'original633_gate_or_intake_reexecuted':False,'ready_for_new_proof_gate':False,'prior_authority_reused_without_reassessment':True}
plan = copy.deepcopy(OLD_PLAN)
plan.update(schema='p196-native634-ordered-new-target-plan/v1',status='INACTIVE_FIXED8_ROOT_REVIEW_AND_ACTIVATION_REQUIRED',accepted_catalog_unchanged=645,targets=TARGETS)
plan['authority'] = {'core_sha256':CORE_SHA,'core_git_blob':identity(CORE_TEXT)['git_blob'],'core_file_in_packet':'core645.json','closure_file':'accepted310_closure.json','closure_git_blob':closure_pin['git_blob'],'closure_sha256':closure_pin['sha256'],'closure_original_context':645,'current645_tuple_identity_verified':True,'accepted_pairs':310,'maximum_ordinal':645,'current_native_acceptance_commit':AUTHORITY_COMMIT,'current_native_acceptance_file':'adopted_authority/current_native_acceptance.json','current_native_acceptance_sha256':identity(ACCEPTANCE_TEXT)['sha256'],'current_assessment_reexecuted':False}
prior_peer = {'path':'adopted_peers/native633_cap_full_review.json',**identity(files['adopted_peers/native633_cap_full_review.json']),'checks':2830,'full_code_path_findings':24,'executed_baseline':True,'complete_report_read':True,'root_gate':{'path':'adopted_peers/native633_root_gate.json',**identity(files['adopted_peers/native633_root_gate.json']),'checks':718,'adopted_unchanged':True}}
plan['providers'] = [{'id':'original633','packet_directory':PROVIDER_PREFIX,'commit':None,'script':'copy_original633_selected310.py','script_sha256':provider_pin['sha256'],'receipt_file':'copy633_receipt.json','members_file':'selected310_members.json','members_sha256_field':'selected310_manifest_sha256','pairs':310,'bytes':PAIR_BYTES,'runtime_archive':spec['auxiliary_runtime_archive'],'receipt_expected':receipt,'zero_counters':copy.deepcopy(OLD_PLAN['providers'][0]['zero_counters']),'input_manifest_file':'provider_inputs/original633.json','input_manifest_sha256':input_pin['sha256'],'peer':{'status':'INDEPENDENT_CURRENT_DELTA_REVIEW_REQUIRED_BEFORE_ROOT_ACTIVATION','prior_full_native633_cap_peer':prior_peer,'prior_source_preserved':True,'current_subject_review_recorded_outside_executable_plan':True},'source_identity':{**provider_pin,'publication':'INACTIVE_LOCAL_PACKET_ROOT_PUBLICATION_PENDING'}}]
plan['provider_catalog'] = {'file':'provider_catalog.json','sha256':catalog_pin['sha256'],'pairs':310,'selected_pairs':310,'excluded_pairs':0,'selected_bytes':PAIR_BYTES,'all_provider_output_bytes':TOTAL_BYTES,'coverage':{'original633':{'available':310,'selected':310,'pair_bytes':PAIR_BYTES,'runtime_zip_bytes':RUNTIME_BYTES}},'selection_rule':'Exactly310 accepted645 tuples: all old309 plus the one accepted original633 prefix result. Runtime ZIP is separate and never a Lean target.'}
transport = {'kind':'ORIGINAL633_PROVIDER_SAVED_RUNTIME_ZIP','provider_id':'original633','archive_relative':'runtime/P196_Completion36_Runtime_51818078399.zip','transport_artifact_id':ARTIFACT_ID,'transport_zip_sha256':ARTIFACT_SHA,'additional_downloads':0}
plan['runtime']['transport'] = transport
plan['builder']['invocation_count'] = 8
plan['builder']['invocation_scope'] = 'Each of8 new targets once: repaired old633 target2 then literal old3-9. Stop on first failed or incomplete original.'
plan['paths'] = {'base_environment':'RUNNER_TEMP','preflight_work_child':'p196_native634_preflight','provider_work_children':{'original633':NEW_PROVIDER_WORK},'runtime_work_child':'p196_native634_runtime36_restore','new_target_work_child':NEW_TARGET_WORK,'accepted_staging':'lean','fresh_each':True,'separate_provider_roots':True}
plan['activation_branch'] = BRANCH
plan['result_rules'] = [
 'Copy only620 accepted source/object bodies plus pinned runtime ZIP from original633. Original logs remain permanently closed.',
 'Stage exact310 accepted inputs. Never pass an accepted module as a compiler/checker target.',
 'Run repaired ae1c then literal old633 targets3-9 once, with original compile, same-object checker and39 audits.',
 'Preserve receipts, snapshots, objects, logs, partial state and successful prefix. Stop at first failure; no retry or catalog append.',
 'Rehash310 inputs,8 sources, tools and predecessors around every target; bind provider receipt,620 files and runtime ZIP before/after.',
 'Project full originals, receipt identities, plan/core/closure/catalog hashes, tools, actual post-binding flags and original_result.json SHA.',
 'Exclude only the exact newly downloaded enclosing original633 ZIP from upload; all copied inputs, runtime ZIP, controls and original evidence remain.',
 'No additional research source, accepted proof replay or global P196 claim.']
plan['reuse_history'] = {'executed_baseline_candidate':ORIGINAL_HEAD,'baseline_plan_sha256':identity(OLD_PLAN_TEXT)['sha256'],'current645_publication':AUTHORITY_COMMIT,'successful_old_prefix_reused_without_replay':[645],'failed926395_preserved':True,'all_resources_literal':True,'independent_source_repair_peer_attached':bool(REPAIR_PEER)}
plan['scope_revision'] = {'old_targets':9,'old_audits':44,'old_inputs':309,'new_targets':8,'new_audits':39,'new_inputs':310,'first_source_replaced':'926395_to_ae1c','old3_to9_target_records_literal':True,'additional_research_sources':0,'proposed_parent':AUTHORITY_COMMIT,'root_scope_file':'root_authority/ROOT_SCOPE.json','root_scope_sha256':identity(SCOPE_TEXT)['sha256']}
require(plan['resources'] == OLD_PLAN['resources'] and plan['acceptance'] == OLD_PLAN['acceptance'], 'Native/acceptance guards literal')
files['target_plan.json'] = js(plan); plan_pin = identity(files['target_plan.json'])
mapping = {identity(OLD_PLAN_TEXT)['sha256']:plan_pin['sha256'],OLD_PLAN['authority']['core_sha256']:CORE_SHA,
 'native633':'native634','original632':'original633','Original632':'Original633','ORIGINAL632':'ORIGINAL633',
 'copy632':'copy633','core644':'core645','selected309':'selected310','Selected309':'Selected310','SELECTED309':'SELECTED310',
 'all309_and9':'all310_and8','all309':'all310','Exact9':'Exact8','exact9':'exact8',
 'Incomplete9':'Incomplete8','PASS_9':'PASS_8','run9':'run8','targets and44':'targets and39'}
numeric = {644:645,309:310,9:8,44:39,618:620,225087055:PAIR_BYTES,17941591868:ARTIFACT_ID}
inverses = {}
for name in ['run_new_targets.py','restore_runtime36.py']:
    before = text(OLD/'controls'/name); after = integer_map(literal_map(before,mapping),numeric)
    if name == 'run_new_targets.py':
        require(after.count("[A-Za-z_0-8.']*") == 1, 'One template-affected import regex')
        after = after.replace("[A-Za-z_0-8.']*", "[A-Za-z_0-9.']*")
    files[name] = after; inverses[name] = line_inverse(before,after)
files['runtime_provider_metadata.json'] = js({'schema':'p196-native634-saved-runtime-provider-metadata/v1','runtime':plan['runtime'],'transport':transport,'runtime_sources_unchanged':True,'executed':False})
base_text = text(ROOT_INPUTS/'actual_base66_workflow_inventory.json'); base_inventory = json.loads(base_text)
require(identity(base_text) == ROOT_PINS['files']['actual_base66_workflow_inventory.json'], 'Exact Root actual66 evidence')
require(base_inventory['base_commit'] == AUTHORITY_COMMIT and base_inventory['base_tree'] == AUTHORITY_TREE and len(base_inventory['workflows']) == 66, 'Actual fixed base66')
observed = {r['path']:(r['sha'],r['size']) for r in base_inventory['workflows']}
prior_inventory = read_json(OLD/'controls/inherited65_workflow_inventory.json')
prior = {r['path']:(r['git_blob'],r['bytes']) for r in prior_inventory['files']}
old_workflow = text(OLD/'controls/workflow.template.yml.txt')
old_wf_path = '.github/workflows/ffba-phase40-sources-native633.yml'
expected_base = {**prior,old_wf_path:(identity(old_workflow)['git_blob'],identity(old_workflow)['bytes'])}
require(observed == expected_base and len(prior) == 65, 'Actual66 equals prior65 plus executed633')
require('.github/workflows/ffba-target-pairs-native628.yml' not in observed and WORKFLOW_PATH not in observed, 'No inferred628 or preexisting634')
inventory = {'schema':'p196-native634-inherited-workflow-identity-inventory/v1','commit':AUTHORITY_COMMIT,'tree':AUTHORITY_TREE,'count':66,
 'files':[{'path':r['path'],'git_blob':r['sha'],'bytes':r['size']} for r in base_inventory['workflows']],
 'expected_total_after_one_new634_workflow':67,'full_old_trigger_body_review_claim':False,'final_candidate_review_owner':'Root',
 'current_parent_scope':'Root observed the exact1094d26a tree:66 workflows, including executed633. Preserve these66 files and add only634.',
 'root_actual_observation':{'preparation_path':'root_authority/actual_base66_workflow_inventory.json',**identity(base_text)},
 'raw_root_observation':{'preparation_path':'root_authority/actual_base66_workflow_inventory_raw.json',**ROOT_PINS['files']['actual_base66_workflow_inventory_raw.json']}}
files['inherited66_workflow_inventory.json'] = js(inventory)
files['README.md'] = '# Native634 PhaseFortyTwoPreimages continuation controls\n\nInactive8-target,39-audit continuation with310 exact accepted645 inputs. Only first source changes to ae1c: one unavailable by_contra tactic is replaced by explicit by_cases; old633 targets3-9 remain literal. No measured repair performance is claimed. One newly accepted prefix object is restored as an input without replay.\n\nRoot owns candidate, fresh branch, activation and original intake. All native guards are unchanged. Only the exact enclosing original633 ZIP is excluded from upload; all copied inputs, runtime ZIP and original evidence remain. Actual base66 is bound to Root immutable-tree observation.\n'
for name,value in files.items(): put('controls/'+name,value)
manifest = {'schema':'p196-native634-runtime-controls-manifest/v1','status':'INACTIVE_FIXED8_PROVIDER_AND_CONTROL_REVIEW_REQUIRED',
 'files':[{'path':name,'sha256':identity(value)['sha256'],'bytes':identity(value)['bytes']} for name,value in sorted(files.items())],
 'python_asts':copy.deepcopy(read_json(OLD/'controls/controls_manifest.json')['python_asts']),
 'provider_input_manifests':['provider_inputs/original633.json'],'compiler_calls':0,'checker_calls':0,'provider_calls':0,'ref_actions':0}
manifest_text = js(manifest); put('controls/controls_manifest.json',manifest_text)
workflow_mapping = {'ci/ffba-phase40-sources-repair633-20261223':BRANCH,OLD_CONTROL_PREFIX:CONTROL_PREFIX,OLD_PROVIDER_PREFIX:PROVIDER_PREFIX,
 'p196_native633_phase40_sources_remaining':NEW_TARGET_WORK,'p196_native633_original632_copy309':NEW_PROVIDER_WORK,
 'P196_Original632_52023951421.zip':DOWNLOAD_NAME,'native633':'native634','original632':'original633','copy632':'copy633',
 'selected309':'selected310','exact309':'exact310','Run9':'Run8','phase40-sources':'phase42-preimages',
 identity(text(OLD/'controls/controls_manifest.json'))['sha256']:identity(manifest_text)['sha256']}
workflow = literal_map(old_workflow,workflow_mapping)
exclusion = '            !'+'$'+'{{ runner.temp }}/'+NEW_PROVIDER_WORK+'/'+DOWNLOAD_NAME+'\n'
require(workflow.count(exclusion) == 1 and len(re.findall(r'^\s*!',workflow,re.M)) == 1, 'One exact upload exclusion')
put('controls/workflow.template.yml.txt',workflow); inverses['workflow.template.yml.txt'] = line_inverse(old_workflow,workflow)
put('preparation/execution_delta.json',{'schema':'p196-native634-complete-execution-delta/v1','baseline_candidate':ORIGINAL_HEAD,
 'baseline_root_binding':identity(CANDIDATE_TEXT),'files':inverses,
 'unchanged_execution_files':{name:identity(files[name]) for name in ['validate_static.py','trusted_build.py','install_runtime36.py','historical_inventory_downloader.py','action_pins.json']},
 'resources_literal':plan['resources'],'new_behavior':'Metadata-only8/39/310/current645/original633 continuation. Existing exact enclosing-ZIP upload exclusion advances to the new download destination; all copy/native decisions remain literal.','no_current_execution':True})
put('preparation/upload_exclusion.json',{'schema':'p196-native634-single-upload-exclusion/v1','provider_work_child':NEW_PROVIDER_WORK,
 'download_name':DOWNLOAD_NAME,'provider_code_destination':'download = work / "'+DOWNLOAD_NAME+'"','workflow_exact_exclusion_line':exclusion,
 'retained_original_artifact':{'id':ARTIFACT_ID,'bytes':ARTIFACT_BYTES,'sha256':ARTIFACT_SHA},'existing_exclusion_path_updated':True,
 'new_exclusions_added':0,'deletion':False,'input_authentication_changes':False,
 'retained_outputs':['620 accepted source/object files','560416578-byte saved runtime ZIP','all manifests and receipts','full controls and source inputs','new source/object/snapshots','complete and partial original logs/results'],
 'compressed_upload_level_unchanged':0,'include_hidden_unchanged':True,'always_upload_unchanged':True})
put('preparation/current_candidate_parent.json',{'commit':AUTHORITY_COMMIT,'tree':AUTHORITY_TREE,'current_authority':645,'actual_inherited_workflows':66,
 'actual_final_candidate_and_activation_owner':'Root','final_parent_tree_authentication':'ROOT_REQUIRED','source_changes_outside_fixed8':False})
for name in ROOT_PINS['files']:
    put('preparation/root_authority/'+name,text(ROOT_INPUTS/name))
put('preparation/root_authority/ENV_FIXED_INPUT_PINS.json',ROOT_PIN_TEXT)
put('preparation/root_authority/remaining8_accepted310_scope_original.json',INTAKE_SCOPE_TEXT)
put('preparation/root_authority/accepted310_closure.json',CLOSURE_TEXT)
put('preparation/serialization_delta.json',{'schema':'p196-native634-exact-scope-serialization/v1','root_scope':identity(SCOPE_TEXT),
 'original_intake_scope':identity(INTAKE_SCOPE_TEXT),'standalone_closure':identity(CLOSURE_TEXT),
 'closure_pairs_literal':CLOSURE['pairs'] == INTAKE_SCOPE['accepted_closure'],
 'targets_before_repair_literal':INTAKE_SCOPE['targets'] == OLD_PLAN['targets'][1:],
 'target_plan':plan_pin,'only_first_source_and_its_review_replaced':TARGETS[1:] == INTAKE_SCOPE['targets'][1:],
 'explicit_first_repair':identity(REPAIR),'proof_inputs_added':[645],
 'old309_tuples_literal':PAIRS[:-1] == read_json(OLD/'controls/accepted309_closure.json')['pairs']})
print(js({'plan':plan_pin,'manifest':identity(manifest_text),'harness':identity(files['run_new_targets.py']),
 'runtime':identity(files['restore_runtime36.py']),'workflow':identity(workflow),'targets':8,'audits':39,'inputs':310,
 'source_bytes':74064,'repair_peer_attached':bool(REPAIR_PEER)}))
