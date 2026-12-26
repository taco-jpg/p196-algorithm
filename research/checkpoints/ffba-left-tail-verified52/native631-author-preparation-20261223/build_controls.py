"""Generate inactive native631 controls by metadata-only executed630 delta."""
from common import *
provider_root=ROOT/'provider'
spec_text=text(provider_root/'copy630_spec.json');spec=json.loads(spec_text)
provider_source=text(provider_root/'copy_original630_selected300.py');provider_pin=identity(provider_source)
files={n:text(OLD/'controls'/n) for n in ['action_pins.json','historical_inventory_downloader.py','install_runtime36.py','trusted_build.py','validate_static.py']}
for target in TARGETS:
 value=REPAIR if target is TARGETS[0] else text(OLD/'controls'/target['source_file'])
 require(identity(value)['sha256']==target['source_sha256'] and identity(value)['bytes']==target['source_bytes'],'Fixed target source')
 files[target['source_file']]=value
files['adopted_peers/native630_cap_full_review.json']=text(BASE/'native630_cap_peer/review.json')
files['adopted_peers/native630_root_gate.json']=js(CANDIDATE['root_gate'])
files['adopted_peers/target_01_prior_cap287.json']=text(REPAIR_DIR/'adopted_peers/original_fb88_cap287.json')
if REPAIR_PEER:
 files['adopted_peers/target_01_repair_root_peer.json']=text(BASE/REPAIR_PEER['report_relative'])
 files['adopted_peers/target_01_repair_root_binding.json']=text(BASE/REPAIR_PEER['binding_relative'])
files['core635.json']=CORE_TEXT
files['adopted_authority/current_native_acceptance.json']=ACCEPTANCE_TEXT
files['accepted300_closure.json']=CLOSURE_TEXT
files['root_authority/ROOT_SCOPE.json']=SCOPE_TEXT
closure_pin=identity(CLOSURE_TEXT)
files['source_selection.json']=js({'schema':'p196-native631-fixed-source-selection/v1','current_accepted_count':635,'source_native_status':'PENDING_NEW_ORIGINAL','final_target':TARGETS[-1]['module'],'target_count':18,'expected_audits':88,'source_bytes':sum(t['source_bytes'] for t in TARGETS),'accepted_input_count':300,'ordered_targets':TARGETS,'selection':'Repaired old630 target7 followed by literal old630 targets8-24.','additional_research_targets':0})
catalog={'schema':'p196-native631-single-provider-catalog/v1','historical_provider_authorities':{'original630':635},'current_tuple_authority':{'accepted_count':635,'core_sha256':CORE_SHA},'union_pairs':300,'selected_pairs':300,'excluded_superset_modules':[],'providers':{'original630':SELECTED}}
files['provider_catalog.json']=js(catalog);catalog_pin=identity(files['provider_catalog.json'])
input_names=sorted([*spec['input_pins'],'copy630_spec.json','copy_original630_selected300.py'])
input_manifest={'schema':'p196-native631-provider-input-manifest/v1','provider':'original630','packet_directory':PROVIDER_PREFIX,'files':[{'path':n,**identity(text(provider_root/n))} for n in input_names],'python_asts':['copy_original630_selected300.py','historical_inventory_downloader.py'],'subject_imports_or_execution':False}
files['provider_inputs/original630.json']=js(input_manifest);input_pin=identity(files['provider_inputs/original630.json'])
receipt={'schema':'p196-original630-selected300-byte-copy-receipt/v1','status':'PASS_BYTE_COPY_ORIGINAL630_SELECTED300_AND_RUNTIME_ONLY','provider_authority_count':635,'artifact_id':ARTIFACT_ID,'artifact_run_id':ORIGINAL_RUN,'artifact_head':ORIGINAL_HEAD,'expected_zip_sha256':ARTIFACT_SHA,'actual_zip_sha256':ARTIFACT_SHA,'expected_zip_bytes':ARTIFACT_BYTES,'core635_sha256':CORE_SHA,'copy_spec_sha256':identity(spec_text)['sha256'],'historical_downloader_sha256':identity(files['historical_inventory_downloader.py'])['sha256'],'download_attempts':1,'download_status':'DOWNLOADED_EXACT_ZIP','copied_pairs':300,'copied_source_files':300,'copied_object_files':300,'copied_runtime_archives':1,'selected_pair_bytes':PAIR_BYTES,'selected_bytes':TOTAL_BYTES,'opened_archive_member_bodies':601,'archive_prefix_previously_observed':False,'new_acceptance_claim':False,'original630_gate_or_intake_reexecuted':False,'ready_for_new_proof_gate':False,'prior_authority_reused_without_reassessment':True}
plan=copy.deepcopy(OLD_PLAN)
plan.update(schema='p196-native631-ordered-new-target-plan/v1',status='INACTIVE_FIXED18_ROOT_REVIEW_AND_ACTIVATION_REQUIRED',accepted_catalog_unchanged=635,targets=TARGETS)
plan['authority']={'core_sha256':CORE_SHA,'core_git_blob':identity(CORE_TEXT)['git_blob'],'core_file_in_packet':'core635.json','closure_file':'accepted300_closure.json','closure_git_blob':closure_pin['git_blob'],'closure_sha256':closure_pin['sha256'],'closure_original_context':635,'current635_tuple_identity_verified':True,'accepted_pairs':300,'maximum_ordinal':635,'current_native_acceptance_commit':AUTHORITY_COMMIT,'current_native_acceptance_file':'adopted_authority/current_native_acceptance.json','current_native_acceptance_sha256':identity(ACCEPTANCE_TEXT)['sha256'],'current_assessment_reexecuted':False}
prior_peer={'path':'adopted_peers/native630_cap_full_review.json',**identity(files['adopted_peers/native630_cap_full_review.json']),'checks':2871,'full_code_path_findings':24,'executed_baseline':True,'complete_report_read':True,'root_gate':{'path':'adopted_peers/native630_root_gate.json',**identity(files['adopted_peers/native630_root_gate.json']),'checks':1655,'adopted_unchanged':True}}
plan['providers']=[{'id':'original630','packet_directory':PROVIDER_PREFIX,'commit':None,'script':'copy_original630_selected300.py','script_sha256':provider_pin['sha256'],'receipt_file':'copy630_receipt.json','members_file':'selected300_members.json','members_sha256_field':'selected300_manifest_sha256','pairs':300,'bytes':PAIR_BYTES,'runtime_archive':spec['auxiliary_runtime_archive'],'receipt_expected':receipt,'zero_counters':copy.deepcopy(OLD_PLAN['providers'][0]['zero_counters']),'input_manifest_file':'provider_inputs/original630.json','input_manifest_sha256':input_pin['sha256'],'peer':{'status':'INDEPENDENT_CURRENT_DELTA_REVIEW_REQUIRED_BEFORE_ROOT_ACTIVATION','prior_full_native630_cap_peer':prior_peer,'prior_source_preserved':True,'current_subject_review_recorded_outside_executable_plan':True},'source_identity':{**provider_pin,'publication':'INACTIVE_LOCAL_PACKET_ROOT_PUBLICATION_PENDING'}}]
plan['provider_catalog']={'file':'provider_catalog.json','sha256':catalog_pin['sha256'],'pairs':300,'selected_pairs':300,'excluded_pairs':0,'selected_bytes':PAIR_BYTES,'all_provider_output_bytes':TOTAL_BYTES,'coverage':{'original630':{'available':300,'selected':300,'pair_bytes':PAIR_BYTES,'runtime_zip_bytes':RUNTIME_BYTES}},'selection_rule':'Exactly300 accepted635 tuples: all old294 plus the six accepted original630 prefix results. Runtime ZIP is separate and never a Lean target.'}
transport={'kind':'ORIGINAL630_PROVIDER_SAVED_RUNTIME_ZIP','provider_id':'original630','archive_relative':'runtime/P196_Completion36_Runtime_51818078399.zip','transport_artifact_id':ARTIFACT_ID,'transport_zip_sha256':ARTIFACT_SHA,'additional_downloads':0}
plan['runtime']['transport']=transport
plan['builder']['invocation_count']=18
plan['builder']['invocation_scope']='Each of18 new targets once: repaired old630 target7 then literal old8-24. Stop on first failed or incomplete original.'
plan['paths']={'base_environment':'RUNNER_TEMP','preflight_work_child':'p196_native631_preflight','provider_work_children':{'original630':NEW_PROVIDER_WORK},'runtime_work_child':'p196_native631_runtime36_restore','new_target_work_child':NEW_TARGET_WORK,'accepted_staging':'lean','fresh_each':True,'separate_provider_roots':True}
plan['activation_branch']=BRANCH
plan['result_rules']=[
 'Copy only600 accepted source/object bodies plus pinned runtime ZIP from original630. Original logs remain permanently closed.',
 'Stage exact300 accepted inputs. Never pass an accepted module as a compiler/checker target.',
 'Run repaired10c4 then literal old630 targets8-24 once, with original compile, same-object checker and88 audits.',
 'Preserve receipts, snapshots, objects, logs, partial state and successful prefix. Stop at first failure; no retry or catalog append.',
 'Rehash300 inputs,18 sources, tools and predecessors around every target; bind provider receipt,600 files and runtime ZIP before/after.',
 'Project full originals, receipt identities, plan/core/closure/catalog hashes, tools, actual post-binding flags and original_result.json SHA.',
 'Exclude only the exact newly downloaded enclosing original630 ZIP from upload; all copied inputs, runtime ZIP, controls and original evidence remain.',
 'No additional research source, accepted proof replay or global P196 claim.',
]
plan['reuse_history']={'executed_baseline_candidate':ORIGINAL_HEAD,'baseline_plan_sha256':identity(OLD_PLAN_TEXT)['sha256'],'current635_publication':AUTHORITY_COMMIT,'successful_old_prefix_reused_without_replay':list(range(630,636)),'failedfb88_preserved':True,'all_resources_literal':True,'independent_source_repair_peer_attached':bool(REPAIR_PEER)}
plan['scope_revision']={'old_targets':24,'old_audits':103,'old_inputs':294,'new_targets':18,'new_audits':88,'new_inputs':300,'first_source_replaced':'fb88_to_10c4','old8_to24_target_records_literal':True,'additional_research_sources':0,'proposed_parent':AUTHORITY_COMMIT,'root_scope_file':'root_authority/ROOT_SCOPE.json','root_scope_sha256':identity(SCOPE_TEXT)['sha256']}
require(plan['resources']==OLD_PLAN['resources'] and plan['acceptance']==OLD_PLAN['acceptance'],'Native/acceptance guards literal')
files['target_plan.json']=js(plan);plan_pin=identity(files['target_plan.json'])
mapping={identity(OLD_PLAN_TEXT)['sha256']:plan_pin['sha256'],OLD_PLAN['authority']['core_sha256']:CORE_SHA,'native630':'native631','original629':'original630','Original629':'Original630','ORIGINAL629':'ORIGINAL630','copy629':'copy630','core629':'core635','selected294':'selected300','Selected294':'Selected300','SELECTED294':'SELECTED300','all294_and24':'all300_and18','all294':'all300','Exact24':'Exact18','exact24':'exact18','Incomplete24':'Incomplete18','PASS_24':'PASS_18','run24':'run18','targets and103':'targets and88'}
numeric={629:635,294:300,24:18,103:88,588:600,189866654:PAIR_BYTES,17937296310:ARTIFACT_ID}
inverses={}
for name in ['run_new_targets.py','restore_runtime36.py']:
 before=text(OLD/'controls'/name);after=integer_map(literal_map(before,mapping),numeric)
 files[name]=after;inverses[name]=line_inverse(before,after)
files['runtime_provider_metadata.json']=js({'schema':'p196-native631-saved-runtime-provider-metadata/v1','runtime':plan['runtime'],'transport':transport,'runtime_sources_unchanged':True,'executed':False})
base_text=text(ROOT_INPUTS/'actual_base63_workflow_inventory.json');base_inventory=json.loads(base_text)
require(identity(base_text)['sha256']=='201cafe284ae494134ee989684db698511fb2222b4bdcb1e1690255255d103f5','Exact Root actual63 evidence')
require(base_inventory['base_commit']==AUTHORITY_COMMIT and base_inventory['base_tree']==AUTHORITY_TREE and len(base_inventory['workflows'])==63,'Actual fixed base63')
observed={r['path']:(r['sha'],r['size']) for r in base_inventory['workflows']}
prior_inventory=read_json(OLD/'controls/inherited62_workflow_inventory.json')
prior={r['path']:(r['git_blob'],r['bytes']) for r in prior_inventory['files']}
old_workflow=text(OLD/'controls/workflow.template.yml.txt');old_wf_path='.github/workflows/ffba-prefix-ports-native630.yml'
expected_base={**prior,old_wf_path:(identity(old_workflow)['git_blob'],identity(old_workflow)['bytes'])}
require(observed==expected_base and len(prior)==62,'Actual63 equals prior62 plus executed630')
require('.github/workflows/ffba-target-pairs-native628.yml' not in observed and WORKFLOW_PATH not in observed,'No inferred628 or preexisting631')
inventory={'schema':'p196-native631-inherited-workflow-identity-inventory/v1','commit':AUTHORITY_COMMIT,'tree':AUTHORITY_TREE,'count':63,'files':[{'path':r['path'],'git_blob':r['sha'],'bytes':r['size']} for r in base_inventory['workflows']],'expected_total_after_one_new631_workflow':64,'full_old_trigger_body_review_claim':False,'final_candidate_review_owner':'Root','current_parent_scope':'Root observed the exact4f63fe36 tree:63 workflows, including executed630. Preserve these63 files and add only631.','root_actual_observation':{'preparation_path':'root_authority/actual_base63_workflow_inventory.json',**identity(base_text)}}
files['inherited63_workflow_inventory.json']=js(inventory)
put('preparation/root_authority/actual_base63_workflow_inventory.json',base_text)
files['README.md']='# Native631 TwoZeroFollowing continuation controls\n\nInactive18-target,88-audit continuation with300 exact accepted635 inputs. Only first source changes to10c4: three scoped clear insertions in the observed failed proof body; old630 targets8-24 remain literal. No measured performance result is claimed. All six newly accepted prefix objects are restored as inputs without replay.\n\nRoot owns candidate, fresh branch, activation and original intake. All native guards are unchanged. Only the exact enclosing original630 ZIP is excluded from upload; all copied inputs, runtime ZIP and original evidence remain. Actual base63 is bound to Root immutable-tree observation.\n'
for n,v in files.items():put('controls/'+n,v)
manifest={'schema':'p196-native631-runtime-controls-manifest/v1','status':'INACTIVE_FIXED18_PROVIDER_AND_CONTROL_REVIEW_REQUIRED','files':[{'path':n,'sha256':identity(v)['sha256'],'bytes':identity(v)['bytes']} for n,v in sorted(files.items())],'python_asts':copy.deepcopy(read_json(OLD/'controls/controls_manifest.json')['python_asts']),'provider_input_manifests':['provider_inputs/original630.json'],'compiler_calls':0,'checker_calls':0,'provider_calls':0,'ref_actions':0}
manifest_text=js(manifest);put('controls/controls_manifest.json',manifest_text)
workflow_mapping={'ci/ffba-prefix-ports-repair630-20261223':BRANCH,OLD_CONTROL_PREFIX:CONTROL_PREFIX,OLD_PROVIDER_PREFIX:PROVIDER_PREFIX,'p196_native630_prefix_ports_remaining':NEW_TARGET_WORK,'p196_native630_original629_copy294':NEW_PROVIDER_WORK,'P196_Original629_52011750824.zip':DOWNLOAD_NAME,'native630':'native631','original629':'original630','copy629':'copy630','selected294':'selected300','exact294':'exact300','Run24':'Run18','prefix-ports':'two-zero-following',identity(text(OLD/'controls/controls_manifest.json'))['sha256']:identity(manifest_text)['sha256']}
workflow=literal_map(old_workflow,workflow_mapping)
exclusion='            !'+'$'+'{{ runner.temp }}/'+NEW_PROVIDER_WORK+'/'+DOWNLOAD_NAME+'\n'
require(workflow.count(exclusion)==1 and len(re.findall(r'^\s*!',workflow,re.M))==1,'One exact upload exclusion')
put('controls/workflow.template.yml.txt',workflow);inverses['workflow.template.yml.txt']=line_inverse(old_workflow,workflow)
put('preparation/execution_delta.json',{'schema':'p196-native631-complete-execution-delta/v1','baseline_candidate':ORIGINAL_HEAD,'baseline_root_binding':identity(CANDIDATE_TEXT),'files':inverses,'unchanged_execution_files':{n:identity(files[n]) for n in ['validate_static.py','trusted_build.py','install_runtime36.py','historical_inventory_downloader.py','action_pins.json']},'resources_literal':plan['resources'],'new_behavior':'Metadata-only18/88/300/current635/original630 continuation. Existing exact enclosing-ZIP upload exclusion advances to the new download destination; all copy/native decisions remain literal.','no_current_execution':True})
put('preparation/upload_exclusion.json',{'schema':'p196-native631-single-upload-exclusion/v1','provider_work_child':NEW_PROVIDER_WORK,'download_name':DOWNLOAD_NAME,'provider_code_destination':'download = work / "'+DOWNLOAD_NAME+'"','workflow_exact_exclusion_line':exclusion,'retained_original_artifact':{'id':ARTIFACT_ID,'bytes':ARTIFACT_BYTES,'sha256':ARTIFACT_SHA},'existing_exclusion_path_updated':True,'new_exclusions_added':0,'deletion':False,'input_authentication_changes':False,'retained_outputs':['600 accepted source/object files','560416578-byte saved runtime ZIP','all manifests and receipts','full controls and source inputs','new source/object/snapshots','complete and partial original logs/results'],'compressed_upload_level_unchanged':0,'include_hidden_unchanged':True,'always_upload_unchanged':True})
put('preparation/current_candidate_parent.json',{'commit':AUTHORITY_COMMIT,'tree':AUTHORITY_TREE,'current_authority':635,'actual_inherited_workflows':63,'actual_final_candidate_and_activation_owner':'Root','final_parent_tree_authentication':'ROOT_REQUIRED','source_changes_outside_fixed18':False})
put('preparation/root_authority/ROOT_SCOPE.json',SCOPE_TEXT)
put('preparation/root_authority/accepted300_closure.json',CLOSURE_TEXT)
put('preparation/root_authority/executed630_candidate_binding.json',CANDIDATE_TEXT)
put('preparation/serialization_delta.json',{'schema':'p196-native631-exact-scope-serialization/v1','root_scope':identity(SCOPE_TEXT),'standalone_closure':identity(CLOSURE_TEXT),'closure_pairs_literal':CLOSURE['pairs']==SCOPE['accepted_closure'],'targets_before_repair_literal':SCOPE['targets']==OLD_PLAN['targets'][6:],'target_plan':plan_pin,'only_first_source_and_its_review_replaced':TARGETS[1:]==SCOPE['targets'][1:],'explicit_first_repair':identity(REPAIR),'proof_inputs_added':list(range(630,636)),'old294_tuples_literal':PAIRS[:-6]==read_json(OLD/'controls/accepted294_closure.json')['pairs']})
print(js({'plan':plan_pin,'manifest':identity(manifest_text),'harness':identity(files['run_new_targets.py']),'runtime':identity(files['restore_runtime36.py']),'workflow':identity(workflow),'targets':18,'audits':88,'inputs':300,'source_bytes':sum(t['source_bytes'] for t in TARGETS),'repair_peer_attached':bool(REPAIR_PEER)}))
