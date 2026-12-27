
const H=Function(load("native635_helpers_code")+load("native635_reconstruction_helpers")+";return {identity,need,cp,jtext};")();
const S=load("native635_reconstruction_scope"),oldPlan=JSON.parse(load("native635_baseline_plan")),spec=load("native635_provider_spec"),providerFiles=load("native635_provider_files"),REPAIR=load("native635_repair_source"),peer=load("native635_repair_peer_recovery");
const TARGETS=H.cp(oldPlan.targets.slice(3)),rp=H.identity(REPAIR);
Object.assign(TARGETS[0],{source_sha256:rp.sha256,source_git_blob:rp.git_blob,source_bytes:rp.bytes});
TARGETS[0].source_review={
 status:peer?"COMPLETE_INDEPENDENT_REPAIR_RECONSTRUCTION_REVIEW_ATTACHED":"PENDING_INDEPENDENT_CAP_RECOVERY_REVIEW_BEFORE_SEAL",
 path:"adopted_peers/target_01_repair_cap_peer.json",new_gate_native_status:"PENDING_FIRST_EXECUTION_OF_REPAIRED_151BE",
 source_only_author_packet:H.identity(load("native635_repair_recovery_map_text")),
 prior_full_source_review:H.cp(oldPlan.targets[3].source_review),
 prior_failed_source:{source_sha256:oldPlan.targets[3].source_sha256,source_git_blob:oldPlan.targets[3].source_git_blob,original_run:S.original.run,position:4,compile_status:"EXIT_1_UNKNOWN_BY_CONTRA_TACTIC",checker_status:"UNSTARTED",accepted:false,original_log:"PERMANENTLY_CLOSED_NO_REACQUISITION"},
 reconstruction:"Exact151be source recovered to its frozen local hash. Old local Cap109 report/map pins are preserved as unavailable history; this record uses a separately disclosed complete recovery review."
};
if(peer)Object.assign(TARGETS[0].source_review,H.identity(peer.report_text),{checks:peer.checks,complete_report_read:true});
const files={};for(const n of["action_pins.json","historical_inventory_downloader.py","install_runtime36.py","trusted_build.py","validate_static.py"])files[n]=load("native635_oldcontrol_"+n);
const sourceTexts=[REPAIR,...["source_a9","source_terminal","source_zero","source_exclusion"].map(x=>load("native635_baseline_"+x))];
for(let i=0;i<5;i++){const t=TARGETS[i],text=sourceTexts[i];H.need(H.identity(text).sha256===t.source_sha256&&H.identity(text).bytes===t.source_bytes,"Target source "+i);files[t.source_file]=text;if(i>0)files[t.source_review.path]=load("native635_baseline_target"+(i+1)+"_prior_peer");}
files["adopted_peers/native634_cap_full_review.json"]=load("native635_baseline_cap634_report");
files["adopted_peers/native634_root_gate.json"]=load("native635_baseline_root634_report");
files["adopted_peers/target_01_prior_cap218.json"]=load("native635_baseline_peer218");
if(peer){files["adopted_peers/target_01_repair_cap_peer.json"]=peer.report_text;files["adopted_peers/target_01_repair_cap_binding.json"]=peer.binding_text;}
files["core648.json"]=load("native635_baseline_core648");
files["adopted_authority/current_native_acceptance.json"]=load("native635_baseline_acceptance648");
files["accepted313_closure.json"]=load("native635_closure_text");
files["root_authority/ROOT_SCOPE.json"]=load("native635_root_scope_published_text");
files["source_selection.json"]=H.jtext({schema:"p196-native635-fixed-source-selection/v1",current_accepted_count:648,source_native_status:"PENDING_NEW_ORIGINAL",final_target:TARGETS[4].module,target_count:5,expected_audits:30,source_bytes:55208,accepted_input_count:313,ordered_targets:TARGETS,selection:"Repaired old634 target4 followed by literal old634 targets5-8.",additional_research_targets:0});
const catalog={schema:"p196-native635-single-provider-catalog/v1",historical_provider_authorities:{original634:648},current_tuple_authority:{accepted_count:648,core_sha256:H.identity(files["core648.json"]).sha256},union_pairs:313,selected_pairs:313,excluded_superset_modules:[],providers:{original634:load("native635_selected")}};
files["provider_catalog.json"]=H.jtext(catalog);
const names=[...Object.keys(spec.input_pins),"copy634_spec.json","copy_original634_selected313.py"].sort();
files["provider_inputs/original634.json"]=H.jtext({schema:"p196-native635-provider-input-manifest/v1",provider:"original634",packet_directory:"original634-selected313-byte-provider-20261223",files:names.map(path=>({path,...H.identity(providerFiles[path])})),python_asts:["copy_original634_selected313.py","historical_inventory_downloader.py"],subject_imports_or_execution:false});
const receipt={schema:"p196-original634-selected313-byte-copy-receipt/v1",status:"PASS_BYTE_COPY_ORIGINAL634_SELECTED313_AND_RUNTIME_ONLY",provider_authority_count:648,artifact_id:S.original.artifact,artifact_run_id:S.original.run,artifact_head:S.original.candidate,expected_zip_sha256:S.original.artifact_sha256,actual_zip_sha256:S.original.artifact_sha256,expected_zip_bytes:S.original.artifact_bytes,core648_sha256:H.identity(files["core648.json"]).sha256,copy_spec_sha256:H.identity(providerFiles["copy634_spec.json"]).sha256,historical_downloader_sha256:H.identity(files["historical_inventory_downloader.py"]).sha256,download_attempts:1,download_status:"DOWNLOADED_EXACT_ZIP",copied_pairs:313,copied_source_files:313,copied_object_files:313,copied_runtime_archives:1,selected_pair_bytes:S.copy.proof_bytes,selected_bytes:S.copy.total_selected_bytes,opened_archive_member_bodies:627,archive_prefix_previously_observed:false,new_acceptance_claim:false,original634_gate_or_intake_reexecuted:false,ready_for_new_proof_gate:false,prior_authority_reused_without_reassessment:true};
store("native635_control_files",files);store("native635_targets",TARGETS);store("native635_expected_provider_receipt",receipt);
text({files:Object.keys(files).length,targets:TARGETS.length,audits:TARGETS.reduce((n,t)=>n+t.expected_audits.length,0),repair_peer_attached:!!peer});
