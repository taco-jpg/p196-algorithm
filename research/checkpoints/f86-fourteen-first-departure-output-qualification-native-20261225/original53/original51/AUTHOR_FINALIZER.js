function finalizeFPP51Gate(core,meta,artifacts,H,verify) {
 const J=x=>JSON.stringify(x,null,2)+"\n",cp=x=>JSON.parse(JSON.stringify(x)),eq=(a,b)=>H.canon(a)===H.canon(b),F={...core.files},R=cp(core.rows),cfg=meta.config;
 const put=(p,s)=>{F[p]=s;R[p]={path:p,mode:"100644",...H.pins(s)};};
 for(const[p,s]of Object.entries(artifacts.texts))put(p,s);
 const code=["run_gate.py","runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","original50/run_gate.py"];
 put("AUTHOR_BASELINE_BINDINGS.json",J({schema:1,config:cfg,claim:meta.claim,baseRows:meta.baseRows,sourceRows:meta.sourceRows,custodyRows:meta.custodyRows,objectReadback:meta.objectReadback,
 coverage:{baseline_current_identities:2229,current_baseline_texts:meta.baseline_text_count,baseline_manifest_prior_whole_aliases:1,current_source_candidate_whole_reuses:57,genuine_Fifth_review_whole_fresh_reads:2,selected_custody_text_fresh_reads:17,selected_custody_source_whole_aliases:2,selected_custody_binary_whole_fresh_reads:1,
 qualification:"Complete current critical text bytes and all actual baseline identities are authenticated. Prior genuine TC50 complete-body review is explicitly reused for inherited bytes. No fresh complete read of every inherited body is claimed."},
 execution:{controller:0,helper:0,Python_AST:0,Lean:0,replay:0,mathematical_model:0,original_provider:0,ref:0}}));
 put("AUTHOR_PREPARATION_HISTORY.json",J({schema:1,status:"DATA_ONLY_AUTHOR_HISTORY",early_checkpoint:artifacts.early,observations:artifacts.observations,fence_rebinding:artifacts.fenceDelta,
 roles:{Fourth_author:"Root",Pruning_author:"Cap",Fifth_author:"Cap",all_three_genuine_source_reviewer:"Audit",current_control_author:"Cap",current_control_review:"PENDING"},
 preserved_history:"The complete actual ThirdColumn50 packet, original failures, source-only labels and selected Third admission bytes remain unchanged.",
 execution:{controller:0,helper:0,Python_AST:0,Lean:0,replay:0,mathematical_model:0,original_provider:0,ref:0}}));
 put("FENCE_AUTHORITY_DELTA.json",J(artifacts.fenceDelta));
 put("BUILD_INPUT_LOCATORS.json",J({schema:1,config:cfg,claim:meta.claim,bindings:"AUTHOR_BASELINE_BINDINGS.json",source_specs:meta.sourceSpecs,
 metadata_builder:"buildFPPMetadata(I,H)",code_builder:"buildFPPCode(I,core,H)",authority_builder:"buildCurrentAuthority(base)",preflight_builder:"buildFPPPreflight(base,config)",
 authority_current_text:"AUTHORITY_ADAPTER.py.txt",preflight_current_text:"PREFLIGHT_ADAPTER.py.txt",finalizer:"finalizeFPP51Gate(core,meta,artifacts,H,verify)",data_only:true}));
 put("BASELINE_CONTRACT.json",J({schema:1,commit:cfg.baseline,root:cfg.baseline_root,tree:cfg.baseline_tree,packet_tree:cfg.baseline_packet,files:2229,genuine_control_review:cfg.baseline_review,
 operative_review:"original50/INDEPENDENT_CONTROL_REVIEW.json",operative_pins:"original50/gate_pins.json",original_pins_sha256:R["original50/gate_pins.json"].sha256,original_controller_sha256:R["original50/run_gate.py"].sha256,
 original_target_admitted_separately:cfg.third_acceptance,all_original_bodies_unchanged:true}));
 put("PREPARATION_SCOPE.json",J({schema:1,status:"INACTIVE_CURRENT_SOURCE_CONTROL_PREPARATION",scope:cfg.scope,enabled:false,proposed_branch:cfg.branch,proposed_workflow:cfg.workflow,
 root_only_activation:true,ref_updates:0,native_execution:0,original_acquisitions:0,accepted_proof_reexecution:0,source_proof_edits:0,audit_edits:0,global_union_claimed:false}));
 put("READINESS.json",J({schema:1,status:"DISABLED_GENUINE_CURRENT_CONTROL_REVIEW_PENDING",scope:cfg.scope,claim:meta.claim.task,accepted_input_admission:cfg.third_acceptance,
 genuine_source_reviews:cfg.source_reviews,ordered_native_stages:core.targets.flatMap(t=>["compile","official_replay","imported_audit"].map(stage=>({module:t.module,stage}))),
 native_acceptance:null,root_live_claim_and_unused_route_check_pending:true}));
 put("FINALIZATION_CONTRACT.json",J({schema:1,status:"ROOT_ONLY_AFTER_GENUINE_CURRENT_CONTROL_REVIEW",allowed_packet_changes:["INDEPENDENT_CONTROL_REVIEW.json","gate_pins.json"],
 review_descriptor_exact_keys:["file","sha256"],review_required_status:core.required_status,allowed_pin_changes:["enabled false to true","exact genuine review descriptor and matching review-file hash","activation_blockers to empty after current Root checks"],
 workflow_copy_exact_from:"WORKFLOW.yml",workflow_destination:cfg.workflow,source_controller_helpers_limits_runtime_changes:false,
 immutable_approval_excludes_only:"INDEPENDENT_CONTROL_REVIEW.json",body_maps_remain_the_frozen_inactive_candidate_maps:true,old_history_maps_not_rewritten:true,root_only_dispatch_and_intake:true}));
 for(const p of ["CONTROL_REVIEW_REQUIREMENTS.json","AUTHOR_DATA_CHECKS.json","AUTHOR_DATA_INPUT_RECIPE.json","OUTPUT_AND_PRESERVATION_POLICY.json","PIN_EXPORT_DATA_MODEL.json","CHANGE_INVENTORY.json","SOURCE_MANIFEST.json","BODY_BINDINGS.json","gate_pins.json"])put(p,"{}\n");
 put("DATA_REPRODUCTION.md",[
 "# Fourth-Pruning-Fifth51 DATA reproduction","",
 "Fetch every AUTHOR_DATA_INPUT_RECIPE.json current_files body from the immutable candidate, preserving exact UTF-8 bytes. Construct files in the recorded order: gate_pins.json first, then the explicit sorted remaining paths.","",
 "Evaluate only AUTHOR_HASH_HELPERS.js and AUTHOR_DATA_CHECKER.js as ordinary JavaScript DATA. Call verifyFourthPruningFifth51Gate(files,H), H={pins,canon,treeFromFiles}, and compare the complete returned object with AUTHOR_DATA_CHECKS.json. Do not execute Python, AST parsing, controller, project helper, Lean, checker, mathematical models, original endpoints or refs.","",
 "The complete2229-body actual ThirdColumn50 baseline is under original50. The complete57-body Fifth candidate plus two selected genuine Fifth review bodies are under source_current; these also preserve exact Fourth/Pruning source and genuine review bodies. All20 selected Third custody bodies are under selected_custody, including its complete raw object.","",
 "All source and literal audit types retain the complete original17/14/five telescope and initial LF. Historical pending labels are unchanged. Genuine d2bba2 admission resolves Third as input51; no accepted proof is reexecuted. Exactly Fourth→Pruning→Fifth receive nine prospective stages, with stop-first-failure and earlier-object preservation.","",
 "SOURCE_MANIFEST and BODY_BINDINGS include every row except those two maps and gate_pins. Their identities are derived from supplied whole bytes. Pins include every body except gate_pins; genuine control approval excludes only INDEPENDENT_CONTROL_REVIEW. Five code hashes are required.","",
 "The translated DATA pin/export loop checks all operative pins and four exact historical object omissions from a future export. It is not a mathematical model or a claim that an archive exists. Exact native3921, helpers, runtime5151, 8GiB/1200CPU+wall/1CPU/64MiB stack and150-minute workflow cap are unchanged.","",
 "Root alone verifies the live task and unused route, supplies genuine current control approval, performs the bounded activation delta, dispatches and collects originals."
 ].join("\n")+"\n");
 put("README.md","# Inactive FourthColumn → Q14Pruning → FifthColumn\n\nExactly51 admitted inputs are restored. Three genuinely source-reviewed new modules/full original17/14/five endpoints have nine sequential prospective stages. No new target is compiled or accepted. All old sources, providers, objects, failures and historical labels remain exact. Root alone activates after genuine current controls and live authority checks.\n");

 const N=Object.keys(R).length, omitted=Object.keys(R).filter(p=>p.endsWith(".olean")).sort(), nativePrefix="r64-fourteen-fourth-pruning-fifth-native/";
 if(omitted.length!==4)throw Error("Expected exactly four preserved historical objects");
 const newObjects=core.targets.map(t=>nativePrefix+"objects/"+t.module.replaceAll(".","/")+".olean").sort();
 put("OUTPUT_AND_PRESERVATION_POLICY.json",J({schema:1,scope:cfg.scope,native_prefix:nativePrefix,bootstrap_prefix:"r64-fourteen-fourth-pruning-fifth-bootstrap/",
 inner_archive:"r64-fourteen-fourth-pruning-fifth-native-evidence.zip",upload_artifact_label:"f86-fourteen-fourth-pruning-fifth-"+String.fromCharCode(36)+"{{ github.run_id }}-"+String.fromCharCode(36)+"{{ github.run_attempt }}",
 exact_new_object_paths:newObjects,post_seal_projection_paths:Object.keys(core.projection),per_file_projection_bytes:16777216,total_projection_bytes:16777216,
 old_objects_omitted_only_from_future_export:omitted.map(p=>({packet_path:p,bytes:R[p].bytes,sha256:R[p].sha256,git_blob_sha1:R[p].git_blob_sha1,mode:R[p].mode,reason:"not_the_new_object",pin_and_provider_validation_required:true})),
 sealed_zip_precedes_console_projection:true,original_artifact_remains_separate_fallback:true,stop_first_failure:true,earlier_new_objects_preserved:true,
 complete_original_archive_exists:false,accepted_proof_reexecution:0,actual_new_native_processes:0}));
 const pinPaths=Object.keys(R).filter(p=>p!=="gate_pins.json").sort(),exported=new Set(Object.keys(R).filter(p=>!p.endsWith(".olean")));
 let present=0;const missing=[];for(const p of pinPaths){if(exported.has(p))present++;else{if(!omitted.includes(p)||!R[p].sha256||!R[p].git_blob_sha1)throw Error("Unbound omitted row");missing.push(p);}}
 put("PIN_EXPORT_DATA_MODEL.json",J({schema:1,status:"TRANSLATED_DATA_PIN_EXPORT_LOOP",all_pin_rows_checked:pinPaths.length,present_pin_rows:present,omitted_pin_rows:missing.length,
 omitted_paths:omitted,naive_missing_lookups:missing,corrected_loop_passed:missing.length===4&&present===pinPaths.length-4,
 execution_basis:"Translated JavaScript DATA traversal of the actual current pin-path and proposed export sets; no archived or controller code executed.",actual_archive_parsed:false,mathematical_model_runs:0,native_processes:0}));
 put("CHANGE_INVENTORY.json",J({schema:1,baseline:cfg.baseline,early:artifacts.early,files:N,complete_baseline_graft:2229,current_source_graft:59,selected_custody_graft:20,
 baseline_mutations:0,source_edits:0,audit_edits:0,old50_import_record_changes:0,new_admitted_input:"ThirdColumn",current_source_targets:core.targets.map(t=>t.module),
 controller_inverse_groups:8,workflow_inverse_groups:8,nonfile_config_inverse_groups:16,actual_fence:meta.claim.task.fence,
 original_control_function_reused_as_authority_only:true,accepted_native_stages_reexecuted:0,current_native_execution:0}));
 put("CONTROL_REVIEW_REQUIREMENTS.json",J({schema:1,required_status:core.required_status,scope:cfg.scope,limits:core.pins.limits,
 current_file_count:N,pin_count:N-1,immutable_approval_count:N-2,code_files:code,approved_code_sha256:Object.fromEntries(code.map(p=>[p,R[p].sha256])),
 review_descriptor_keys:["file","sha256"],immutable_approval_excludes_only:"INDEPENDENT_CONTROL_REVIEW.json",approved_handoff_file:"ACCEPTED51_HANDOFF.json",
 current_claim:meta.claim.task,current_source_reviews:cfg.source_reviews,accepted_input_admission:cfg.third_acceptance,
 baseline_commit:cfg.baseline,baseline_genuine_control_review:cfg.baseline_review,controller_inverse_groups:8,workflow_inverse_groups:8,nonfile_config_inverse_groups:16,
 expected_original_telescope:{binders:17,premises:14,conclusion_implications:5},native_unit:{bytes:3921,sha256:"cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4"},
 graph:{nodes:54,accepted_inputs:51,new_modules:3,project_edges:90,standard_edges:5},full_source_and_literal_audit_types_required:true,
 require_complete_whole_current_code:true,require_exact_baseline_and_object_identity:true,require_all_runtime_and_mode_postguards:true,
 require_stop_first_failure_and_earlier_object_preservation:true,require_actual_projection_paths_and_four_bound_object_omissions:true,
 author_checks_are_not_independent_approval:true,root_only_finalization_activation_and_intake:true}));
 const recipe=["gate_pins.json",...Object.keys(F).filter(p=>p!=="gate_pins.json").sort()];
 put("AUTHOR_DATA_INPUT_RECIPE.json",J({schema:1,entrypoint:"verifyFourthPruningFifth51Gate(files,H)",helper:"AUTHOR_HASH_HELPERS.js",
 checker:"AUTHOR_DATA_CHECKER.js",report:"AUTHOR_DATA_CHECKS.json",H:["pins","canon","treeFromFiles"],current_files:recipe,current_text_count:recipe.length,
 insertion_order:"Exactly this current_files array; gate_pins.json first, remaining paths sorted.",
 immutable_body_count:N,baseline_reuse_rows:2229,selected_binary_identity:"AUTHOR_BASELINE_BINDINGS.json.objectReadback",
 input_rule:"Read these exact current candidate paths, preserving complete UTF-8 bytes. The other inherited and binary rows are authenticated by actual Git trees, prior complete-body receipts and current saved object verification.",
 candidate_execution:false,Python_AST_execution:false,mathematical_model_execution:false}));
 function regenerate(){
  const excluded=["SOURCE_MANIFEST.json","BODY_BINDINGS.json","gate_pins.json"],rows=Object.values(R).filter(r=>!excluded.includes(r.path)).sort((a,b)=>a.path.localeCompare(b.path));
  const body={schema:1,status:"FROZEN_CURRENT_INACTIVE_GATE_BODY_BINDINGS",excluded,rows};
  const text=J(body);put("SOURCE_MANIFEST.json",text);put("BODY_BINDINGS.json",text);
  const pins=cp(core.pins);pins.files=Object.fromEntries(Object.keys(R).filter(p=>p!=="gate_pins.json").sort().map(p=>[p,R[p].sha256]));
  pins.control_review={file:"INDEPENDENT_CONTROL_REVIEW.json",sha256:R["INDEPENDENT_CONTROL_REVIEW.json"].sha256};
  put("gate_pins.json",J(pins));
 }
 regenerate();
 const input=()=>Object.fromEntries(recipe.map(p=>[p,F[p]]));
 const first=verify(input(),H);
 if(first.failed.length)return {files:F,rows:R,report:first,stable:false,recipe,phase:"first_DATA_pass"};
 put("AUTHOR_DATA_CHECKS.json",J(first));regenerate();
 const second=verify(input(),H);
 if(second.failed.length||!eq(first,second))return {files:F,rows:R,report:second,first_report:first,stable:false,recipe,phase:"stable_report_check"};
 if(Object.keys(R).length!==N)throw Error("Finalizer changed path count");
 return {files:F,rows:R,report:second,stable:true,recipe,packet_tree:H.treeFromFiles(Object.values(R)).sha,total_bytes:Object.values(R).reduce((n,r)=>n+r.bytes,0),
 counts:{files:N,pins:N-1,immutable:N-2,code:code.length}};
}
