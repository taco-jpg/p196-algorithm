return function planAndCoordinator(U,load,store){
 const {C,raw,old,get,put,desc,pin,history,program,inherited}=U,src=pin(raw("source")),api=pin(raw("api")),rootAPI=pin(raw("rootAPI")),F=JSON.parse(raw("failurePeer")),n=load("R6:checkoutComputed");
 const p=JSON.parse(old("plan.json"));history("plan.json");
 const rename=s=>s.replaceAll("lookup_key_meaning_repair5","lookup_key_meaning_repair6").replaceAll("lookup-key-meaning-repair5","lookup-key-meaning-repair6").replaceAll("LookupKeyMeaningRepair5","LookupKeyMeaningRepair6").replaceAll("REPAIR5","REPAIR6");
 const mapping={workflow_sha256:"workflow.yml.draft",parent_source_inventory_sha256:"history/parent_source_inventory.json",
 harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",
 inventory_sha256:"compile_source/harness/import_inventory.json",endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",compile_contract_sha256:"compile_source/first_compile_contract.json",
 dependency_guard_sha256:"require_actual_dependencies.py",dependency_binding_sha256:"dependency_binding.json",acceptance_contracts_sha256:"acceptance_contracts.json",requirements_sha256:"requirements.json",
 restorer_sha256:"restore_inputs.py",installer_sha256:"install_new_source.py",checkout_payload_index_sha256:"checkout_payload_index.json",checkout_transport_contract_sha256:"checkout_transport_contract.json",
 material_source_repair_contract_sha256:"material_source_repair_contract.json",stdout_export_contract_sha256:"stdout_export_contract.json"};
 for(const[k,path]of Object.entries(mapping))p[k]=desc(path).sha256;
 Object.assign(p,{schema:"p196-profile-factored-numeric-correspondence-repair6-first-compile-plan-v1",
 branch:rename(p.branch),workflow_path:rename(p.workflow_path),package:C.prefix,parent_source_prefix:C.sourcePrefix,compile_preparation_commit:C.source,parent_source_files:5,
 source_sha256:src.sha256,source_bytes:src.bytes,source_api_review_sha256:api.sha256,source_preparation_review_sha256:api.sha256,
 protected_paths:2471,distinct_payloads:1495,prospective_compile_protection_entries:2472,compiler_command:p.compiler_command.map(rename),
 required_review_status:rename(p.required_review_status),required_compile_status:rename(p.required_compile_status),dispatch_schema:rename(p.dispatch_schema),
 source_preparation_review_role:"Genuine independent123 source/API comparisons and Root33 adoption of the three-edit abstract-selector repair6; current target UNCOMPILED.",
 operations_parent_commit:C.donor,operations_parent_review_commit:"c52af6d3c26075ffa77691918717971f1ce408cf",
 operations_parent_review_sha256:pin(raw("acceptedOps")).sha256,operations_parent_review_git_blob:pin(raw("acceptedOps")).git_blob,
 operations_parent_review_path:"accepted_donor/repair5_operations_review.json",
 original_protected_paths_preserved:2461,original_payloads_preserved:1485,
 resource_repair_record_sha256:pin(raw("source_prep")).sha256,resource_repair_derivation_sha256:pin(raw("source_delta")).sha256,
 repair_index:6,lookup_key_meaning_repair_index:6,current_source_API_lookup_repair_index:6,
 declaration_progress_contract:desc("selector_repair6_evidence/declaration_progress_contract.json"),
 checkout_payload_tree:n.tree,checkout_payload_count:n.count,checkout_total_payload_bytes:n.total,checkout_maximum_payload_bytes:n.max,
 root_source_adoption_commit:C.rootAPI,root_source_adoption_sha256:rootAPI.sha256,
 material_source_record_sha256:pin(raw("source_prep")).sha256,material_source_derivation_sha256:pin(raw("source_delta")).sha256,
 latest_failed_source_sha256:F.source.sha256,latest_failed_source_activation:F.source_commit,latest_failed_source_run_id:F.run_id,latest_failed_source_job_id:F.job_id,
 latest_failure_custody_commit:F.complete_custody_commit,latest_failure_verification_commit:C.failure,latest_failure_verification_sha256:pin(raw("failurePeer")).sha256,
 latest_failure_receipt_sha256:F.compiler_receipt.sha256,latest_failure_log_sha256:F.compiler_log.sha256,
 latest_failed_compiler_status:F.compiler_status,latest_failed_compiler_returncode:F.returncode,
 current_elaboration_repair_source_API_status:JSON.parse(raw("api")).status,
 decoder_source_sha256:desc("decoder/decode_owned_compile_stdout.js").sha256,decoder_source_git_blob:desc("decoder/decode_owned_compile_stdout.js").git_blob,
 decoder_function:"decodeFactoredNumericCorrespondenceLookupKeyMeaningRepair6OwnedDiagnostics",
 inherited_metadata_scope:inherited("plan.json"),
 historical_failure_field_scope:"All unmodified original_/previous_ failure and cumulative-count fields retain their exact earlier historical meaning. current_closed_predecessor is the genuine closed repair5 timeout; no cumulative new total is inferred.",
 current_closed_predecessor:load("R6:currentFailure"),
 current_source_repair:{index:6,source_commit:C.source,source:src,exact_edits:3,private_equality:"lookupKey_route_alias",private_proof:"rfl",lookupKey_route_implementation_changed:true,public_case_behavior_preserved:true,source_only:true}
 });
 p.compile_source_files=p.compile_source_files.map(row=>({...desc("compile_source/"+row.path),path:row.path}));
 p.stdout_diagnostic={...p.stdout_diagnostic,schema:rename(p.stdout_diagnostic.schema),
 sha256:desc("print_retained_diagnostics.py").sha256,producer_sha256:desc("print_retained_diagnostics.py").sha256,
 producer_git_blob:desc("print_retained_diagnostics.py").git_blob,producer_bytes:desc("print_retained_diagnostics.py").bytes};
 put("plan.json",p);
 const q="run_first_compile.py";history(q);
 program(q,[["lookup_key_meaning_repair5","lookup_key_meaning_repair6"],[pin(old("plan.json")).sha256,desc("plan.json").sha256],
 ["PROTECTED_COUNT = int('2461')","PROTECTED_COUNT = int('2471')"],
 ["len(parent_inventory['files']) == 10","len(parent_inventory['files']) == 5"],
 ["All 10 reviewed structural-repair5 source-preparation files","All 5 reviewed abstract-selector-repair6 source-preparation files"],
 ["plan['source_sha256'], 24193","plan['source_sha256'], 23918"]]);
 return {plan:desc("plan.json"),coordinator:desc(q),source:src,counts:[p.protected_paths,p.distinct_payloads,p.prospective_compile_protection_entries]};
};