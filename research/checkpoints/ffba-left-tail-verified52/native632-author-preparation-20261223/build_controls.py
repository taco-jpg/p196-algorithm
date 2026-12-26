"""Generate inactive native632 controls by metadata-only executed631 delta."""
from common import *
provider_root=ROOT/'provider'
spec_text=text(provider_root/'copy631_spec.json');spec=json.loads(spec_text)
provider_source=text(provider_root/'copy_original631_selected301.py');provider_pin=identity(provider_source)
files={n:text(OLD/'controls'/n) for n in ['action_pins.json','historical_inventory_downloader.py','install_runtime36.py','trusted_build.py','validate_static.py']}
for target in TARGETS:
 value=REPAIR if target is TARGETS[0] else text(OLD/'controls'/target['source_file'])
 require(identity(value)['sha256']==target['source_sha256'] and identity(value)['bytes']==target['source_bytes'],'Fixed target source')
 files[target['source_file']]=value
files['adopted_peers/native631_cap_full_review.json']=text(BASE/'native631_cap_peer/review.json')
files['adopted_peers/native631_root_gate.json']=js(CANDIDATE['root_static_report'])
files['adopted_peers/target_01_prior_cap343.json']=text(REPAIR_DIR/'author_packet/adopted_peers/original_a0aa_cap343.json')
if REPAIR_PEER:
 files['adopted_peers/target_01_repair_cap_peer.json']=text(BASE/REPAIR_PEER['report_relative'])
 files['adopted_peers/target_01_repair_cap_binding.json']=text(BASE/REPAIR_PEER['binding_relative'])
files['core636.json']=CORE_TEXT
files['adopted_authority/current_native_acceptance.json']=ACCEPTANCE_TEXT
files['accepted301_closure.json']=CLOSURE_TEXT
files['root_authority/ROOT_SCOPE.json']=SCOPE_TEXT
closure_pin=identity(CLOSURE_TEXT)
files['source_selection.json']=js({'schema':'p196-native632-fixed-source-selection/v1','current_accepted_count':636,'source_native_status':'PENDING_NEW_ORIGINAL','final_target':TARGETS[-1]['module'],'target_count':17,'expected_audits':84,'source_bytes':sum(t['source_bytes'] for t in TARGETS),'accepted_input_count':301,'ordered_targets':TARGETS,'selection':'Repaired old631 target2 followed by literal old631 targets3-18.','additional_research_targets':0})
catalog={'schema':'p196-native632-single-provider-catalog/v1','historical_provider_authorities':{'original631':636},'current_tuple_authority':{'accepted_count':636,'core_sha256':CORE_SHA},'union_pairs':301,'selected_pairs':301,'excluded_superset_modules':[],'providers':{'original631':SELECTED}}
files['provider_catalog.json']=js(catalog);catalog_pin=identity(files['provider_catalog.json'])
input_names=sorted([*spec['input_pins'],'copy631_spec.json','copy_original631_selected301.py'])
input_manifest={'schema':'p196-native632-provider-input-manifest/v1','provider':'original631','packet_directory':PROVIDER_PREFIX,'files':[{'path':n,**identity(text(provider_root/n))} for n in input_names],'python_asts':['copy_original631_selected301.py','historical_inventory_downloader.py'],'subject_imports_or_execution':False}
files['provider_inputs/original631.json']=js(input_manifest);input_pin=identity(files['provider_inputs/original631.json'])
receipt={'schema':'p196-original631-selected301-byte-copy-receipt/v1','status':'PASS_BYTE_COPY_ORIGINAL631_SELECTED301_AND_RUNTIME_ONLY','provider_authority_count':636,'artifact_id':ARTIFACT_ID,'artifact_run_id':ORIGINAL_RUN,'artifact_head':ORIGINAL_HEAD,'expected_zip_sha256':ARTIFACT_SHA,'actual_zip_sha256':ARTIFACT_SHA,'expected_zip_bytes':ARTIFACT_BYTES,'core636_sha256':CORE_SHA,'copy_spec_sha256':identity(spec_text)['sha256'],'historical_downloader_sha256':identity(files['historical_inventory_downloader.py'])['sha256'],'download_attempts':1,'download_status':'DOWNLOADED_EXACT_ZIP','copied_pairs':301,'copied_source_files':301,'copied_object_files':301,'copied_runtime_archives':1,'selected_pair_bytes':PAIR_BYTES,'selected_bytes':TOTAL_BYTES,'opened_archive_member_bodies':603,'archive_prefix_previously_observed':False,'new_acceptance_claim':False,'original631_gate_or_intake_reexecuted':False,'ready_for_new_proof_gate':False,'prior_authority_reused_without_reassessment':True}
plan=copy.deepcopy(OLD_PLAN)
plan.update(schema='p196-native632-ordered-new-target-plan/v1',status='INACTIVE_FIXED17_ROOT_REVIEW_AND_ACTIVATION_REQUIRED',accepted_catalog_unchanged=636,targets=TARGETS)
plan['authority']={'core_sha256':CORE_SHA,'core_git_blob':identity(CORE_TEXT)['git_blob'],'core_file_in_packet':'core636.json','closure_file':'accepted301_closure.json','closure_git_blob':closure_pin['git_blob'],'closure_sha256':closure_pin['sha256'],'closure_original_context':636,'current636_tuple_identity_verified':True,'accepted_pairs':301,'maximum_ordinal':636,'current_native_acceptance_commit':AUTHORITY_COMMIT,'current_native_acceptance_file':'adopted_authority/current_native_acceptance.json','current_native_acceptance_sha256':identity(ACCEPTANCE_TEXT)['sha256'],'current_assessment_reexecuted':False}
prior_peer={'path':'adopted_peers/native631_cap_full_review.json',**identity(files['adopted_peers/native631_cap_full_review.json']),'checks':2847,'full_code_path_findings':24,'executed_baseline':True,'complete_report_read':True,'root_gate':{'path':'adopted_peers/native631_root_gate.json',**identity(files['adopted_peers/native631_root_gate.json']),'checks':1699,'adopted_unchanged':True}}
plan['providers']=[{'id':'original631','packet_directory':PROVIDER_PREFIX,'commit':None,'script':'copy_original631_selected301.py','script_sha256':provider_pin['sha256'],'receipt_file':'copy631_receipt.json','members_file':'selected301_members.json','members_sha256_field':'selected301_manifest_sha256','pairs':301,'bytes':PAIR_BYTES,'runtime_archive':spec['auxiliary_runtime_archive'],'receipt_expected':receipt,'zero_counters':copy.deepcopy(OLD_PLAN['providers'][0]['zero_counters']),'input_manifest_file':'provider_inputs/original631.json','input_manifest_sha256':input_pin['sha256'],'peer':{'status':'INDEPENDENT_CURRENT_DELTA_REVIEW_REQUIRED_BEFORE_ROOT_ACTIVATION','prior_full_native631_cap_peer':prior_peer,'prior_source_preserved':True,'current_subject_review_recorded_outside_executable_plan':True},'source_identity':{**provider_pin,'publication':'INACTIVE_LOCAL_PACKET_ROOT_PUBLICATION_PENDING'}}]
plan['provider_catalog']={'file':'provider_catalog.json','sha256':catalog_pin['sha256'],'pairs':301,'selected_pairs':301,'excluded_pairs':0,'selected_bytes':PAIR_BYTES,'all_provider_output_bytes':TOTAL_BYTES,'coverage':{'original631':{'available':301,'selected':301,'pair_bytes':PAIR_BYTES,'runtime_zip_bytes':RUNTIME_BYTES}},'selection_rule':'Exactly301 accepted636 tuples: all old300 plus the one accepted original631 prefix result. Runtime ZIP is separate and never a Lean target.'}
transport={'kind':'ORIGINAL631_PROVIDER_SAVED_RUNTIME_ZIP','provider_id':'original631','archive_relative':'runtime/P196_Completion36_Runtime_51818078399.zip','transport_artifact_id':ARTIFACT_ID,'transport_zip_sha256':ARTIFACT_SHA,'additional_downloads':0}
plan['runtime']['transport']=transport
plan['builder']['invocation_count']=17
plan['builder']['invocation_scope']='Each of17 new targets once: repaired old631 target2 then literal old3-18. Stop on first failed or incomplete original.'
plan['paths']={'base_environment':'RUNNER_TEMP','preflight_work_child':'p196_native632_preflight','provider_work_children':{'original631':NEW_PROVIDER_WORK},'runtime_work_child':'p196_native632_runtime36_restore','new_target_work_child':NEW_TARGET_WORK,'accepted_staging':'lean','fresh_each':True,'separate_provider_roots':True}
plan['activation_branch']=BRANCH
plan['result_rules']=[
 'Copy only602 accepted source/object bodies plus pinned runtime ZIP from original631. Original logs remain permanently closed.',
 'Stage exact301 accepted inputs. Never pass an accepted module as a compiler/checker target.',
 'Run repaired7c7989 then literal old631 targets3-18 once, with original compile, same-object checker and84 audits.',
 'Preserve receipts, snapshots, objects, logs, partial state and successful prefix. Stop at first failure; no retry or catalog append.',
 'Rehash301 inputs,17 sources, tools and predecessors around every target; bind provider receipt,602 files and runtime ZIP before/after.',
 'Project full originals, receipt identities, plan/core/closure/catalog hashes, tools, actual post-binding flags and original_result.json SHA.',
 'Exclude only the exact newly downloaded enclosing original631 ZIP from upload; all copied inputs, runtime ZIP, controls and original evidence remain.',
 'No additional research source, accepted proof replay or global P196 claim.',
]
plan['reuse_history']={'executed_baseline_candidate':ORIGINAL_HEAD,'baseline_plan_sha256':identity(OLD_PLAN_TEXT)['sha256'],'current636_publication':AUTHORITY_COMMIT,'successful_old_prefix_reused_without_replay':[636],'faileda0aa_preserved':True,'all_resources_literal':True,'independent_source_repair_peer_attached':bool(REPAIR_PEER)}
plan['scope_revision']={'old_targets':18,'old_audits':88,'old_inputs':300,'new_targets':17,'new_audits':84,'new_inputs':301,'first_source_replaced':'a0aa_to_7c7989','old3_to18_target_records_literal':True,'additional_research_sources':0,'proposed_parent':AUTHORITY_COMMIT,'root_scope_file':'root_authority/ROOT_SCOPE.json','root_scope_sha256':identity(SCOPE_TEXT)['sha256']}
require(plan['resources']==OLD_PLAN['resources'] and plan['acceptance']==OLD_PLAN['acceptance'],'Native/acceptance guards literal')
files['target_plan.json']=js(plan);plan_pin=identity(files['target_plan.json'])
mapping={identity(OLD_PLAN_TEXT)['sha256']:plan_pin['sha256'],OLD_PLAN['authority']['core_sha256']:CORE_SHA,'native631':'native632','original630':'original631','Original630':'Original631','ORIGINAL630':'ORIGINAL631','copy630':'copy631','core635':'core636','selected300':'selected301','Selected300':'Selected301','SELECTED300':'SELECTED301','all300_and18':'all301_and17','all300':'all301','Exact18':'Exact17','exact18':'exact17','Incomplete18':'Incomplete17','PASS_18':'PASS_17','run18':'run17','targets and88':'targets and84'}
numeric={635:636,300:301,18:17,88:84,600:602,202850250:PAIR_BYTES,17939186893:ARTIFACT_ID}
inverses={}
for name in ['run_new_targets.py','restore_runtime36.py']:
 before=text(OLD/'controls'/name);after=integer_map(literal_map(before,mapping),numeric)
 files[name]=after;inverses[name]=line_inverse(before,after)
files['runtime_provider_metadata.json']=js({'schema':'p196-native632-saved-runtime-provider-metadata/v1','runtime':plan['runtime'],'transport':transport,'runtime_sources_unchanged':True,'executed':False})
base_text=text(ROOT_INPUTS/'actual_base64_workflow_inventory.json');base_inventory=json.loads(base_text)
require(identity(base_text)['sha256']=='b550479107d80765357218e7fa2a7727dd43a459b79376fd18673efd53361ed9','Exact Root actual64 evidence')
require(base_inventory['base_commit']==AUTHORITY_COMMIT and base_inventory['base_tree']==AUTHORITY_TREE and len(base_inventory['workflows'])==64,'Actual fixed base64')
observed={r['path']:(r['sha'],r['size']) for r in base_inventory['workflows']}
prior_inventory=read_json(OLD/'controls/inherited63_workflow_inventory.json')
prior={r['path']:(r['git_blob'],r['bytes']) for r in prior_inventory['files']}
old_workflow=text(OLD/'controls/workflow.template.yml.txt');old_wf_path='.github/workflows/ffba-two-zero-following-native631.yml'
expected_base={**prior,old_wf_path:(identity(old_workflow)['git_blob'],identity(old_workflow)['bytes'])}
require(observed==expected_base and len(prior)==63,'Actual64 equals prior63 plus executed631')
require('.github/workflows/ffba-target-pairs-native628.yml' not in observed and WORKFLOW_PATH not in observed,'No inferred628 or preexisting632')
inventory={'schema':'p196-native632-inherited-workflow-identity-inventory/v1','commit':AUTHORITY_COMMIT,'tree':AUTHORITY_TREE,'count':64,'files':[{'path':r['path'],'git_blob':r['sha'],'bytes':r['size']} for r in base_inventory['workflows']],'expected_total_after_one_new632_workflow':65,'full_old_trigger_body_review_claim':False,'final_candidate_review_owner':'Root','current_parent_scope':'Root observed the exact0a5fcaf3 tree:64 workflows, including executed631. Preserve these64 files and add only632.','root_actual_observation':{'preparation_path':'root_authority/actual_base64_workflow_inventory.json',**identity(base_text)}}
files['inherited64_workflow_inventory.json']=js(inventory)
put('preparation/root_authority/actual_base64_workflow_inventory.json',base_text)
files['README.md']='# Native632 TwoLateZero continuation controls\n\nInactive17-target,84-audit continuation with301 exact accepted636 inputs. Only first source changes to7c7989: two direct cancellation/simplification replacements in the observed failed proof body; old631 targets3-18 remain literal. No measured performance result is claimed. The one newly accepted prefix object is restored as an input without replay.\n\nRoot owns candidate, fresh branch, activation and original intake. All native guards are unchanged. Only the exact enclosing original631 ZIP is excluded from upload; all copied inputs, runtime ZIP and original evidence remain. Actual base64 is bound to Root immutable-tree observation.\n'
for n,v in files.items():put('controls/'+n,v)
manifest={'schema':'p196-native632-runtime-controls-manifest/v1','status':'INACTIVE_FIXED17_PROVIDER_AND_CONTROL_REVIEW_REQUIRED','files':[{'path':n,'sha256':identity(v)['sha256'],'bytes':identity(v)['bytes']} for n,v in sorted(files.items())],'python_asts':copy.deepcopy(read_json(OLD/'controls/controls_manifest.json')['python_asts']),'provider_input_manifests':['provider_inputs/original631.json'],'compiler_calls':0,'checker_calls':0,'provider_calls':0,'ref_actions':0}
manifest_text=js(manifest);put('controls/controls_manifest.json',manifest_text)
workflow_mapping={'ci/ffba-two-zero-following-repair631-20261223':BRANCH,OLD_CONTROL_PREFIX:CONTROL_PREFIX,OLD_PROVIDER_PREFIX:PROVIDER_PREFIX,'p196_native631_two_zero_following_remaining':NEW_TARGET_WORK,'p196_native631_original630_copy300':NEW_PROVIDER_WORK,'P196_Original630_52016707711.zip':DOWNLOAD_NAME,'native631':'native632','original630':'original631','copy630':'copy631','selected300':'selected301','exact300':'exact301','Run18':'Run17','two-zero-following':'two-late-zero',identity(text(OLD/'controls/controls_manifest.json'))['sha256']:identity(manifest_text)['sha256']}
workflow=literal_map(old_workflow,workflow_mapping)
exclusion='            !'+'$'+'{{ runner.temp }}/'+NEW_PROVIDER_WORK+'/'+DOWNLOAD_NAME+'\n'
require(workflow.count(exclusion)==1 and len(re.findall(r'^\s*!',workflow,re.M))==1,'One exact upload exclusion')
put('controls/workflow.template.yml.txt',workflow);inverses['workflow.template.yml.txt']=line_inverse(old_workflow,workflow)
put('preparation/execution_delta.json',{'schema':'p196-native632-complete-execution-delta/v1','baseline_candidate':ORIGINAL_HEAD,'baseline_root_binding':identity(CANDIDATE_TEXT),'files':inverses,'unchanged_execution_files':{n:identity(files[n]) for n in ['validate_static.py','trusted_build.py','install_runtime36.py','historical_inventory_downloader.py','action_pins.json']},'resources_literal':plan['resources'],'new_behavior':'Metadata-only17/84/301/current636/original631 continuation. Existing exact enclosing-ZIP upload exclusion advances to the new download destination; all copy/native decisions remain literal.','no_current_execution':True})
put('preparation/upload_exclusion.json',{'schema':'p196-native632-single-upload-exclusion/v1','provider_work_child':NEW_PROVIDER_WORK,'download_name':DOWNLOAD_NAME,'provider_code_destination':'download = work / "'+DOWNLOAD_NAME+'"','workflow_exact_exclusion_line':exclusion,'retained_original_artifact':{'id':ARTIFACT_ID,'bytes':ARTIFACT_BYTES,'sha256':ARTIFACT_SHA},'existing_exclusion_path_updated':True,'new_exclusions_added':0,'deletion':False,'input_authentication_changes':False,'retained_outputs':['602 accepted source/object files','560416578-byte saved runtime ZIP','all manifests and receipts','full controls and source inputs','new source/object/snapshots','complete and partial original logs/results'],'compressed_upload_level_unchanged':0,'include_hidden_unchanged':True,'always_upload_unchanged':True})
put('preparation/current_candidate_parent.json',{'commit':AUTHORITY_COMMIT,'tree':AUTHORITY_TREE,'current_authority':636,'actual_inherited_workflows':64,'actual_final_candidate_and_activation_owner':'Root','final_parent_tree_authentication':'ROOT_REQUIRED','source_changes_outside_fixed17':False})
put('preparation/root_authority/ROOT_SCOPE.json',SCOPE_TEXT)
put('preparation/root_authority/accepted301_closure.json',CLOSURE_TEXT)
put('preparation/root_authority/executed631_candidate_binding.json',CANDIDATE_TEXT)
put('preparation/serialization_delta.json',{'schema':'p196-native632-exact-scope-serialization/v1','root_scope':identity(SCOPE_TEXT),'standalone_closure':identity(CLOSURE_TEXT),'closure_pairs_literal':CLOSURE['pairs']==SCOPE['accepted_closure'],'targets_before_repair_literal':SCOPE['targets']==OLD_PLAN['targets'][1:],'target_plan':plan_pin,'only_first_source_and_its_review_replaced':TARGETS[1:]==SCOPE['targets'][1:],'explicit_first_repair':identity(REPAIR),'proof_inputs_added':[636],'old300_tuples_literal':PAIRS[:-1]==read_json(OLD/'controls/accepted300_closure.json')['pairs']})
print(js({'plan':plan_pin,'manifest':identity(manifest_text),'harness':identity(files['run_new_targets.py']),'runtime':identity(files['restore_runtime36.py']),'workflow':identity(workflow),'targets':17,'audits':84,'inputs':301,'source_bytes':sum(t['source_bytes'] for t in TARGETS),'repair_peer_attached':bool(REPAIR_PEER)}))
