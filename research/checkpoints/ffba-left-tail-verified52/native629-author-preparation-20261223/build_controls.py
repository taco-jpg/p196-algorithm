"""Generate inactive native629 controls; no subject or native execution."""
from common import *
provider_root=ROOT/'provider'
spec_text=text(provider_root/'copy628_spec.json'); spec=json.loads(spec_text)
provider_source=text(provider_root/'copy_original628_selected293.py'); provider_pin=identity(provider_source)
files={}
for name in ['action_pins.json','historical_inventory_downloader.py','install_runtime36.py','trusted_build.py','validate_static.py']:
 files[name]=text(OLD/'controls'/name)
for target in TARGETS:
 value=REPAIR if target is TARGETS[0] else text(OLD/'controls'/target['source_file'])
 require(identity(value)['sha256']==target['source_sha256'] and identity(value)['bytes']==target['source_bytes'],'Fixed target source')
 files[target['source_file']]=value
files['adopted_peers/native628_cap_full_review.json']=text(BASE/'native628_cap_peer/review.json')
files['adopted_peers/native628_cap_full_binding.json']=text(BASE/'native628_cap_peer/LOCAL_BINDING.json')
files['adopted_peers/target_01_prior_root467.json']=text(BASE/'triple_sources_repairf6/author_packet/adopted_peers/original_f6f_root467.json')
if REPAIR_PEER:
 files['adopted_peers/target_01_repair_tail_peer.json']=text(BASE/REPAIR_PEER['report_relative'])
 files['adopted_peers/target_01_repair_tail_binding.json']=text(BASE/REPAIR_PEER['binding_relative'])
files['core628.json']=CORE_TEXT
files['adopted_authority/current_native_acceptance.json']=ACCEPTANCE_TEXT
files['accepted293_closure.json']=CLOSURE_TEXT
files['root_authority/ROOT_SCOPE.json']=SCOPE_TEXT
closure_pin=identity(CLOSURE_TEXT)
files['source_selection.json']=js({'schema':'p196-native629-fixed-source-selection/v1','current_accepted_count':628,'source_native_status':'PENDING_NEW_ORIGINAL','final_target':TARGETS[-1]['module'],'target_count':25,'expected_audits':105,'source_bytes':sum(t['source_bytes'] for t in TARGETS),'accepted_input_count':293,'ordered_targets':TARGETS,'selection':'Repaired old628 target2 followed by literal old628 targets3-26.','additional_research_targets':0})
catalog={'schema':'p196-native629-single-provider-catalog/v1','historical_provider_authorities':{'original628':628},'current_tuple_authority':{'accepted_count':628,'core_sha256':CORE_SHA},'union_pairs':293,'selected_pairs':293,'excluded_superset_modules':[],'providers':{'original628':SELECTED}}
files['provider_catalog.json']=js(catalog); catalog_pin=identity(files['provider_catalog.json'])
input_names=sorted([*spec['input_pins'],'copy628_spec.json','copy_original628_selected293.py'])
input_manifest={'schema':'p196-native629-provider-input-manifest/v1','provider':'original628','packet_directory':PROVIDER_PREFIX,'files':[{'path':n,**identity(text(provider_root/n))} for n in input_names],'python_asts':['copy_original628_selected293.py','historical_inventory_downloader.py'],'subject_imports_or_execution':False}
files['provider_inputs/original628.json']=js(input_manifest); input_pin=identity(files['provider_inputs/original628.json'])
receipt={'schema':'p196-original628-selected293-byte-copy-receipt/v1','status':'PASS_BYTE_COPY_ORIGINAL628_SELECTED293_AND_RUNTIME_ONLY','provider_authority_count':628,'artifact_id':ARTIFACT_ID,'artifact_run_id':ORIGINAL_RUN,'artifact_head':ORIGINAL_HEAD,'expected_zip_sha256':ARTIFACT_SHA,'actual_zip_sha256':ARTIFACT_SHA,'expected_zip_bytes':ARTIFACT_BYTES,'core628_sha256':CORE_SHA,'copy_spec_sha256':identity(spec_text)['sha256'],'historical_downloader_sha256':identity(files['historical_inventory_downloader.py'])['sha256'],'download_attempts':1,'download_status':'DOWNLOADED_EXACT_ZIP','copied_pairs':293,'copied_source_files':293,'copied_object_files':293,'copied_runtime_archives':1,'selected_pair_bytes':PAIR_BYTES,'selected_bytes':TOTAL_BYTES,'opened_archive_member_bodies':587,'archive_prefix_previously_observed':False,'new_acceptance_claim':False,'original628_gate_or_intake_reexecuted':False,'ready_for_new_proof_gate':False,'prior_authority_reused_without_reassessment':True}
plan=copy.deepcopy(OLD_PLAN)
plan.update(schema='p196-native629-ordered-new-target-plan/v1',status='INACTIVE_FIXED25_ROOT_REVIEW_AND_ACTIVATION_REQUIRED',accepted_catalog_unchanged=628,targets=TARGETS)
plan['authority']={'core_sha256':CORE_SHA,'core_git_blob':identity(CORE_TEXT)['git_blob'],'core_file_in_packet':'core628.json','closure_file':'accepted293_closure.json','closure_git_blob':closure_pin['git_blob'],'closure_sha256':closure_pin['sha256'],'closure_original_context':628,'current628_tuple_identity_verified':True,'accepted_pairs':293,'maximum_ordinal':628,'current_native_acceptance_commit':AUTHORITY_COMMIT,'current_native_acceptance_file':'adopted_authority/current_native_acceptance.json','current_native_acceptance_sha256':identity(ACCEPTANCE_TEXT)['sha256'],'current_assessment_reexecuted':False}
plan['providers']=[{'id':'original628','packet_directory':PROVIDER_PREFIX,'commit':None,'script':'copy_original628_selected293.py','script_sha256':provider_pin['sha256'],'receipt_file':'copy628_receipt.json','members_file':'selected293_members.json','members_sha256_field':'selected293_manifest_sha256','pairs':293,'bytes':PAIR_BYTES,'runtime_archive':spec['auxiliary_runtime_archive'],'receipt_expected':receipt,'zero_counters':copy.deepcopy(OLD_PLAN['providers'][0]['zero_counters']),'input_manifest_file':'provider_inputs/original628.json','input_manifest_sha256':input_pin['sha256'],'peer':{'status':'INDEPENDENT_CURRENT_DELTA_REVIEW_REQUIRED_BEFORE_ROOT_ACTIVATION','prior_full_native628_cap_peer':{'path':'adopted_peers/native628_cap_full_review.json',**identity(files['adopted_peers/native628_cap_full_review.json']),'checks':2292,'full_code_path_findings':24,'executed_baseline':True,'complete_report_read':True},'prior_source_preserved':True,'current_subject_review_recorded_outside_executable_plan':True},'source_identity':{**provider_pin,'publication':'INACTIVE_LOCAL_PACKET_ROOT_PUBLICATION_PENDING'}}]
plan['provider_catalog']={'file':'provider_catalog.json','sha256':catalog_pin['sha256'],'pairs':293,'selected_pairs':293,'excluded_pairs':0,'selected_bytes':PAIR_BYTES,'all_provider_output_bytes':TOTAL_BYTES,'coverage':{'original628':{'available':293,'selected':293,'pair_bytes':PAIR_BYTES,'runtime_zip_bytes':RUNTIME_BYTES}},'selection_rule':'Exact293 accepted628 tuples: all old292 plus the one accepted original628 result. Runtime ZIP is separate and never a Lean target.'}
transport={'kind':'ORIGINAL628_PROVIDER_SAVED_RUNTIME_ZIP','provider_id':'original628','archive_relative':'runtime/P196_Completion36_Runtime_51818078399.zip','transport_artifact_id':ARTIFACT_ID,'transport_zip_sha256':ARTIFACT_SHA,'additional_downloads':0}
plan['runtime']['transport']=transport
plan['builder']['invocation_count']=25
plan['builder']['invocation_scope']='Each of25 new targets once: repaired old628 target2 then literal old3-26. Stop on first failed or incomplete original.'
plan['paths']={'base_environment':'RUNNER_TEMP','preflight_work_child':'p196_native629_preflight','provider_work_children':{'original628':NEW_PROVIDER_WORK},'runtime_work_child':'p196_native629_runtime36_restore','new_target_work_child':NEW_TARGET_WORK,'accepted_staging':'lean','fresh_each':True,'separate_provider_roots':True}
plan['activation_branch']=BRANCH
plan['result_rules']=[
 'Copy only586 accepted source/object bodies plus pinned runtime ZIP from original628. Original logs remain permanently closed.',
 'Stage exact293 accepted inputs. Never pass an accepted module as a compiler/checker target.',
 'Run repaired2bd5 then literal old628 targets3-26 once, with original compile, same-object checker and105 audits.',
 'Preserve receipts, snapshots, objects, logs, partial state and successful prefix. Stop at first failure; no retry or catalog append.',
 'Rehash293 inputs,25 sources, tools and predecessors around every target; bind provider receipt,586 files and runtime ZIP before/after.',
 'Project full originals, receipt identities, plan/core/closure/catalog hashes, tools, actual post-binding flags and original_result.json SHA.',
 'Exclude only the exact newly downloaded enclosing original628 ZIP from upload; all copied inputs, runtime ZIP, controls and original evidence remain.',
 'No additional research source, accepted proof replay or global P196 claim.']
plan['reuse_history']={'executed_baseline_candidate':ORIGINAL_HEAD,'baseline_plan_sha256':identity(OLD_PLAN_TEXT)['sha256'],'current628_publication':AUTHORITY_COMMIT,'successful_old_prefix_reused_without_replay':[628],'failed_f6f_preserved':True,'all_resources_literal':True,'independent_source_repair_peer_attached':bool(REPAIR_PEER)}
plan['scope_revision']={'old_targets':26,'old_audits':107,'old_inputs':292,'new_targets':25,'new_audits':105,'new_inputs':293,'first_source_replaced':'f6f_to_2bd5','old3_to26_target_records_literal':True,'additional_research_sources':0,'proposed_parent':AUTHORITY_COMMIT,'root_scope_file':'root_authority/ROOT_SCOPE.json','root_scope_sha256':identity(SCOPE_TEXT)['sha256']}
require(plan['resources']==OLD_PLAN['resources'] and plan['acceptance']==OLD_PLAN['acceptance'],'All native and acceptance guards literal')
files['target_plan.json']=js(plan); plan_pin=identity(files['target_plan.json'])
mapping={identity(OLD_PLAN_TEXT)['sha256']:plan_pin['sha256'],OLD_PLAN['authority']['core_sha256']:CORE_SHA,
 'native628':'native629','original627':'original628','Original627':'Original628','ORIGINAL627':'ORIGINAL628',
 'copy627':'copy628','selected292':'selected293','Selected292':'Selected293','SELECTED292':'SELECTED293',
 'all292_and26':'all293_and25','all292':'all293','Exact26':'Exact25','exact26':'exact25','Incomplete26':'Incomplete25','PASS_26':'PASS_25','run26':'run25','targets and107':'targets and105'}
numeric={627:628,292:293,26:25,107:105,584:586,181483281:PAIR_BYTES,17931748875:ARTIFACT_ID}
inverses={}
for name in ['run_new_targets.py','restore_runtime36.py']:
 before=text(OLD/'controls'/name); after=integer_map(literal_map(before,mapping),numeric)
 files[name]=after; inverses[name]=line_inverse(before,after)
files['runtime_provider_metadata.json']=js({'schema':'p196-native629-saved-runtime-provider-metadata/v1','runtime':plan['runtime'],'transport':transport,'runtime_sources_unchanged':True,'executed':False})
prior_inventory=read_json(OLD/'controls/inherited61_workflow_inventory.json')
base_text=text(BASE/'native629_root_inputs/actual_base61_workflow_inventory.json')
base_inventory=json.loads(base_text)
require(identity(base_text)['sha256']=='30ae007c9859bc1198a149c45b2c49fd274674889664c5dbeb39f41eb8d7e2ac','Exact Root live61 observation')
require(base_inventory['commit']==AUTHORITY_COMMIT and base_inventory['count']==61,'Actual fixed base61')
normalize=lambda rows:{r['path']:(r['git_blob'],r['bytes']) for r in rows}
require(normalize(base_inventory['files'])==normalize(prior_inventory['files']),'All61 prior identities match actual base')
require(all(r['type']=='file' for r in base_inventory['files']),'Actual base regular workflow files')
workflow_entries=[r for r in CANDIDATE['files'] if r['path'].startswith('.github/workflows/')]
require(CANDIDATE['workflow']['inherited61_unchanged'] and len(workflow_entries)==1,'Actual executed628 workflow inventory')
new_entry=workflow_entries[0]
require(identity(text(OLD/'controls/workflow.template.yml.txt'))=={k:new_entry[k] for k in ['bytes','sha256','git_blob']},'Exact executed628 workflow body')
require(new_entry['path'] not in normalize(base_inventory['files']),'Executed628 workflow is absent from fixed base')
inventory={'schema':'p196-native629-inherited-workflow-identity-inventory/v2','commit':AUTHORITY_COMMIT,'count':61,'files':copy.deepcopy(base_inventory['files']),'expected_total_after_one_new629_workflow':62,'full_old_trigger_body_review_claim':False,'final_candidate_review_owner':'Root','executed_baseline_candidate_not_inherited_workflow':ORIGINAL_HEAD,'current_parent_scope':'The exact fixed1a2dbb05 tree has61 workflows. Executed628 is an additional commit parent only; its workflow is absent from this base tree. Preserve all61 actual-base files and add only the new629 workflow.','root_live_observation':{'preparation_path':'root_authority/actual_base61_workflow_inventory.json',**identity(base_text)}}
files['inherited61_workflow_inventory.json']=js(inventory)
put('preparation/root_authority/actual_base61_workflow_inventory.json',base_text)
files['README.md']='# Native629 TripleSources continuation controls\n\nInactive25-target,105-audit continuation with293 exact accepted628 inputs. Only the first source changes to the2bd5 proof repair of the observed failure; old628 targets3-26 remain literal. The repair is uncompiled and has no measured performance result. Accepted628 is restored as an input and never replayed.\n\nRoot owns the final candidate, fresh branch, activation and original intake. The executed proof/runtime guards are unchanged. The single passive upload exclusion now names only the newly downloaded enclosing original628 ZIP; every copied input, saved runtime ZIP, control and original result remains retained.\n'
for name,value in files.items(): put('controls/'+name,value)
manifest={'schema':'p196-native629-runtime-controls-manifest/v1','status':'INACTIVE_FIXED25_PROVIDER_AND_CONTROL_REVIEW_REQUIRED','files':[{'path':name,'sha256':identity(value)['sha256'],'bytes':identity(value)['bytes']} for name,value in sorted(files.items())],'python_asts':copy.deepcopy(read_json(OLD/'controls/controls_manifest.json')['python_asts']),'provider_input_manifests':['provider_inputs/original628.json'],'compiler_calls':0,'checker_calls':0,'provider_calls':0,'ref_actions':0}
manifest_text=js(manifest); put('controls/controls_manifest.json',manifest_text)
old_workflow=text(OLD/'controls/workflow.template.yml.txt')
workflow_mapping={
 'ci/ffba-target-pairs-repair628-20261223':BRANCH,
 'native628-target-pairs-runtime-controls-20261223':CONTROL_PREFIX,
 'original627-selected292-byte-provider-20261223':PROVIDER_PREFIX,
 'p196_native628_target_pairs_remaining':NEW_TARGET_WORK,
 'p196_native628_original627_copy292':NEW_PROVIDER_WORK,
 'P196_Original627_52000184635.zip':DOWNLOAD_NAME,
 'native628':'native629','original627':'original628','copy627':'copy628','selected292':'selected293','exact292':'exact293','Run26':'Run25','target-pairs':'triple-sources',
 identity(text(OLD/'controls/controls_manifest.json'))['sha256']:identity(manifest_text)['sha256']}
workflow=literal_map(old_workflow,workflow_mapping)
exclusion='            !'+'$'+'{{ runner.temp }}/'+NEW_PROVIDER_WORK+'/'+DOWNLOAD_NAME+'\n'
require(workflow.count(exclusion)==1 and len(re.findall(r'^\s*!',workflow,re.M))==1,'One exact upload exclusion')
put('controls/workflow.template.yml.txt',workflow)
inverses['workflow.template.yml.txt']=line_inverse(old_workflow,workflow)
put('preparation/execution_delta.json',{'schema':'p196-native629-complete-execution-delta/v1','baseline_candidate':ORIGINAL_HEAD,'baseline_root_binding':identity(text(INTAKE/'root_candidate_binding.json')),'files':inverses,'unchanged_execution_files':{n:identity(files[n]) for n in ['validate_static.py','trusted_build.py','install_runtime36.py','historical_inventory_downloader.py','action_pins.json']},'resources_literal':plan['resources'],'new_behavior':'Exact continuation metadata only:25 targets/105 audits/293 inputs/current628/original628 byte transport. The existing single upload exclusion is updated to the exact new enclosing ZIP destination, with no insertion/deletion or change to copy/native decisions.','no_current_execution':True})
put('preparation/upload_exclusion.json',{'schema':'p196-native629-single-upload-exclusion/v1','provider_work_child':NEW_PROVIDER_WORK,'download_name':DOWNLOAD_NAME,'provider_code_destination':'download = work / "'+DOWNLOAD_NAME+'"','workflow_exact_exclusion_line':exclusion,'retained_original_artifact':{'id':ARTIFACT_ID,'bytes':ARTIFACT_BYTES,'sha256':ARTIFACT_SHA},'existing_exclusion_path_updated':True,'new_exclusions_added':0,'deletion':False,'input_authentication_changes':False,'retained_outputs':['586 accepted source/object files','560416578-byte saved runtime ZIP','all manifests and receipts','full controls and source inputs','new source/object/snapshots','complete and partial original logs/results'],'compressed_upload_level_unchanged':0,'include_hidden_unchanged':True,'always_upload_unchanged':True})
put('preparation/current_candidate_parent.json',{'commit':AUTHORITY_COMMIT,'current_authority':628,'actual_final_candidate_and_activation_owner':'Root','final_parent_tree_authentication':'ROOT_REQUIRED','source_changes_outside_fixed25':False})
put('preparation/root_authority/ROOT_SCOPE.json',SCOPE_TEXT)
put('preparation/root_authority/accepted293_closure.json',CLOSURE_TEXT)
print(js({'plan':plan_pin,'manifest':identity(manifest_text),'harness':identity(files['run_new_targets.py']),'runtime':identity(files['restore_runtime36.py']),'workflow':identity(workflow),'targets':25,'audits':105,'inputs':293,'source_bytes':sum(t['source_bytes'] for t in TARGETS),'repair_peer_attached':bool(REPAIR_PEER)}))
