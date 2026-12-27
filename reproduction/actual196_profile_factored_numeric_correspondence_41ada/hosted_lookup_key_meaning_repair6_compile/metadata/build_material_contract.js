return function material(U,load,store){
 const {C,raw,old,put,desc,history,pin}=U;
 const A=JSON.parse(raw("api")),R=JSON.parse(raw("rootAPI")),F=JSON.parse(raw("failurePeer")),RF=JSON.parse(raw("failureRoot")),P=JSON.parse(raw("failurePrimary"));
 const select=(o,ks)=>Object.fromEntries(ks.map(k=>{if(!(k in o))throw Error("Absent selector "+k);return[k,o[k]];}));
 for(const p of ["plan.json","requirements.json","compile_source/harness/execution_inputs.json"])history(p);
 const a=load("R6:aliases");for(const[key,path]of [["compiler_receipt","selector_repair6_evidence/previous_compile_receipt.json"],["compiler_log","selector_repair6_evidence/previous_compiler.log"]]){
 const r=F[key];a[path]={path,bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob,origin_commit:F.complete_custody_commit,origin_path:F.complete_custody_prefix+"/"+r.path,role:"EXACT_ACCEPTED_PREVIOUS_FAILURE_RAW"};}store("R6:aliases",a);
 const contract={
 schema:"p196-factored-abstract-selector-repair6-compile-binding-v1",
 status:"BOUND_ROOT_REVIEWED_REPAIR6_REPAIR5_INTAKE_CLOSED",
 module:A.module,module_count:1,endpoint_count:4,endpoints:A.ordered_endpoints,
 source_commit:C.source,source_tree:A.reviewed_tree,source:pin(raw("source")),previous_source:pin(raw("previous_source")),lookup_key_meaning_repair_index:6,
 source_API_commit:C.api,root_source_adoption_commit:C.rootAPI,source_API:desc("selector_repair6_evidence/source_API_review.json"),
 root_source_adoption:desc("selector_repair6_evidence/root_source_API_adoption.json"),source_review_request:desc("selector_repair6_evidence/source/review_request.json"),
 required_source_API_fields:select(A,["status","reviewed_commit","reviewed_tree","module","source","source_sha256","source_git_blob","source_bytes","source_status","source_only","source_API_reviewed","exact_forward_edits","exact_scoped_inverse_edits","public_statement_bytes_unchanged","public_proof_bodies_unchanged","all_public_definition_bodies_unchanged","changed_public_definition","other_definitions_unchanged","generic_selector_unchanged","private_route_alias_statement_unchanged","private_route_alias_proof","accepted_imports","total_closure","ordered_endpoints","resource_limits_unchanged","resource_benefit_observed","compiler_calls","actual_object","full_kernel_acceptance","no_new_assumptions","no_sorry_admit_custom_axiom_or_native_decide_added","P196"]),
 required_root_source_fields:select(R,["status","module","source_commit","source","independent_peer","independent_review","independent_passes","Root_current_consumer_passes","exact_peer_paths","endpoints","endpoint_count","accepted_imports","total_closure","lookupKey_route_implementation_changed","empty_singleton_multiple_case_behavior_preserved","public_statement_bytes_unchanged","public_proof_bodies_unchanged","private_alias_proof","source_only","source_compiler_calls","actual_object","full_kernel_acceptance","resource_benefit_observed","resource_limits_unchanged","current_failure_adoption","P196"]),
 source_inventory:desc("selector_repair6_evidence/inherited_dependency_inventory.json"),
 source_preparation:desc("selector_repair6_evidence/source/source_preparation.json"),
 source_derivation:desc("selector_repair6_evidence/source/exact_source_changes.json"),
 progress:desc("selector_repair6_evidence/declaration_progress_contract.json"),resource_limits:desc("elaboration_repair_evidence/resource_limits.json"),
 limits:JSON.parse(old("elaboration_repair_evidence/resource_limits.json")),progress_markers:24,maximum_progress_raw_bytes:1062,
 donor_commit:C.donor,historical_gate_package:"history/accepted_lookup_key_meaning_repair2_operations",
 donor_plan:desc("history/repair5_exact/plan.json"),donor_requirements:desc("history/repair5_exact/requirements.json"),
 donor_inputs:desc("history/repair5_exact/compile_source/harness/execution_inputs.json"),
 independent_failure_commit:C.failure,independent_failure_review:desc("selector_repair6_evidence/independent_failure_review.json"),
 root_failure_adoption_commit:C.failureRoot,root_failure_adoption:desc("selector_repair6_evidence/root_failure_adoption.json"),
 root_failure_verification:desc("selector_repair6_evidence/root_failure_verification.json"),
 closed_predecessor_actual:F.actual,previous_receipt_sha256:F.compiler_receipt.sha256,previous_log_sha256:F.compiler_log.sha256,
 required_independent_failure_fields:select(F,["status","actual","module","source","compiler_status","returncode","source_compiler_calls","current_source_target_compilations","accepted_imports","prospective_total_closure","original_protected_inputs","actual_compile_protection_entries","protected_inputs_unchanged","all_87_dependency_pairs_preserved","markers","marker02_reached","exact_failed_command_not_inferred","actual_object","compiled_only_report","full_kernel_acceptance","official_replays","fresh_imported_axiom_audits","original_requests","decoder_invocations","archive_requests","original_and_decoder_permanently_closed","new_independent_checks","new_independent_passes","current_failed_checks"]),
 required_root_failure_fields:select(RF,["status","actual","source","Root_primary","Root_primary_checks","independent_review","independent_pin","independent_checks","Root_consumer_checks","exact_peer_paths","all_current_checks_pass","actual_status","actual_object","full_kernel_acceptance","original_requests","decoder_invocations","archive_requests","original_and_decoder_closed","no_failed_source_retry_authorized","separate_material_source_repair"]),
 required_primary_failure_fields:select(P,["status","actual","source","compiler_status","returncode","compiler_log_pin","markers","exact_failed_command_not_inferred","protected_entries","protected_inputs_unchanged","accepted_imports","total_closure","new_primary_checks","all_checks_pass","source_compiler_calls","old_import_compiles","old_proof_replays","official_replays","original_requests","decoder_invocations","archive_requests","original_and_decoder_closed","actual_object","full_kernel_acceptance"]),
 added_protections:load("R6:addedProtections").map(({destination,package:p})=>({destination,package:p})),
 added_protection_count:10,protected_paths:2471,payload_locators:1495,prospective_compile_protections:2472,
 current_requirements_sha256:desc("requirements.json").sha256,current_execution_inputs_sha256:desc("compile_source/harness/execution_inputs.json").sha256,
 new_target_compiler_limit:1,current_source_compiler_calls:0,accepted_import_compiles:0,accepted_import_replays:0,original_retries:0,
 actual_compile:null,actual_object:null,actual_official_acceptance:null,source_only:true,execution_authorized:false
 };
 history("material_source_repair_contract.json");put("material_source_repair_contract.json",contract);
 const sourceFiles=[["ProfileFactoredNumericCorrespondence.lean.txt","source"],["previous_source.lean.txt","previous_source"],["exact_source_changes.json","source_delta"],["review_request.json","source_request"],["source_preparation.json","source_prep"]].map(([path,key])=>({path,...pin(raw(key))}));
 put("parent_source_inventory.json",{schema:"p196-commit-bound-reviewed-source-inventory-v1",repository:C.repo,commit:C.source,prefix:C.sourcePrefix,files:sourceFiles,source_only:true});
 return {contract:desc("material_source_repair_contract.json"),sourceFields:Object.keys(contract.required_source_API_fields).length,rootFields:Object.keys(contract.required_root_source_fields).length,parentFiles:sourceFiles.length};
};