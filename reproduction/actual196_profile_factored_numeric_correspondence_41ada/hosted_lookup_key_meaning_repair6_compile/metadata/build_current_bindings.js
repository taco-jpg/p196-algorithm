return function finishBindings(U,load,store){
 const {C,raw,old,get,put,desc,pin,history,inherited}=U,plan=U.data("plan.json"),src=pin(raw("source")),F=JSON.parse(raw("failurePeer"));
 const rename=s=>s.replaceAll("lookup_key_meaning_repair5","lookup_key_meaning_repair6").replaceAll("lookup-key-meaning-repair5","lookup-key-meaning-repair6").replaceAll("LookupKeyMeaningRepair5","LookupKeyMeaningRepair6");
 const predecessor={...F.actual,verification_commit:C.failure,verification:desc("selector_repair6_evidence/independent_failure_review.json"),
 Root_adoption_commit:C.failureRoot,custody_commit:F.complete_custody_commit,source:F.source,compiler_status:F.compiler_status,compiler_returncode:F.returncode,
 compile_helper_invocations:F.source_compiler_calls,prior_protected_inputs:F.original_protected_inputs,actual_protected_inputs:F.actual_compile_protection_entries,
 accepted_object:null,original_log_requests:1,decoder_invocations:1,archive_requests:0,permanently_closed:true,exact_failed_command_unisolated:true};
 let p="decoder/role_projection.json",r=JSON.parse(rename(old(p)));history(p);
 Object.assign(r,{schema:"p196-factored-repair6-owned-role-projection-v1",producer_sha256:desc("print_retained_diagnostics.py").sha256,
 decoder_sha256:desc("decoder/decode_owned_compile_stdout.js").sha256,donor_source_commit:C.donor});
 put(p,r);
 p="decoder/new_source_contract.json";history(p);r=JSON.parse(rename(old(p)));
 Object.assign(r,{schema:"p196-factored-repair6-current-operations-owned-decoder-contract-v1",
 decoder:desc("decoder/decode_owned_compile_stdout.js"),producer:desc("print_retained_diagnostics.py"),export_contract:desc("stdout_export_contract.json"),
 role_projection:desc("decoder/role_projection.json"),prepared_operations_prefix:C.prefix,prepared_operations_commit:null,prepared_plan:desc("plan.json"),
 prepared_mathematical_source_commit:C.source,prepared_mathematical_source:src,source_API_commit:C.api,source_API:desc("selector_repair6_evidence/source_API_review.json"),
 current_dependency_guard_sha256:desc("require_actual_dependencies.py").sha256,
 accepted_parent_decoder_commit:C.donor,accepted_parent_decoder_source:pin(old("decoder/decode_owned_compile_stdout.js")),
 accepted_parent_binding_contract:desc("history/repair5_exact/decoder/new_source_contract.json"),
 current_source_delta_scope:"Only repair5-to-repair6 owned paths, protocol and function name. Five byte helpers, parser predicates, role order and every bound remain unchanged.",
 closed_predecessor:predecessor,prepared_source_API_commit:C.api,prepared_source_API:desc("selector_repair6_evidence/source_API_review.json"),
 parent_decoder_source_commit:C.donor,parent_decoder_source:pin(old("decoder/decode_owned_compile_stdout.js")),
 parent_decoder_review_commit:"c52af6d3c26075ffa77691918717971f1ce408cf",parent_decoder_review:desc("accepted_donor/repair5_decoder_review.json")});
 put(p,r);
 p="original_intake_binding_contract.json";history(p);r=JSON.parse(rename(old(p)));
 Object.assign(r,{schema:"p196-factored-lookup-key-meaning-repair6-future-original-binding-contract-v1",
 prepared_mathematical_source:src,prepared_source_commit:C.source,operations_source_commit:null,operations_plan:desc("plan.json"),
 expected_branch:plan.branch,expected_workflow:plan.workflow_path,fixed_role_projection:desc("decoder/role_projection.json"),
 decoder:desc("decoder/decode_owned_compile_stdout.js"),producer:desc("print_retained_diagnostics.py"),export_contract:desc("stdout_export_contract.json"),closed_predecessor:predecessor,
 current_coordinator:desc("run_first_compile.py"),current_decoder_contract:desc("decoder/new_source_contract.json")});
 put(p,r);
 p="named_dispatch_fields.json";history(p);r=JSON.parse(old(p));r.schema="p196-repair6-current-source-dispatch-fields-v1";r.source_sha256=desc("run_first_compile.py").sha256;put(p,r);
 p="source_only_boundary.json";history(p);r=JSON.parse(old(p));
 Object.assign(r,{schema:"p196-factored-repair6-current-source-only-boundary-v1",current_source_commit:C.source,current_source:src,
 Root_source_API_commit:C.rootAPI,Root_source_API:desc("selector_repair6_evidence/root_source_API_adoption.json"),
 source_delta:{operations:3,substitutions:3,source_byte_delta:src.bytes-pin(raw("previous_source")).bytes,lookupKey_route_implementation_changed:true,same_case_behavior_preserved:true,public_types_and_proof_bodies_unchanged:true,source_compiler_calls:0,proof_acceptance:false},
 current_closed_predecessor:predecessor,donor_operations_commit:C.donor,donor_old_protected_paths:2461,donor_old_payload_locators:1485,
 current_protected_paths:2471,current_payload_locators:1495,prospective_compile_protection_entries:2472,new_current_evidence_paths:10,
 current_root_source_API_adoption:C.rootAPI,current_operations_parent:C.donor});
 put(p,r);
 put("metadata/repair6_program_source_derivations.json",{schema:"p196-exact-program-source-derivatives-v1",donor_commit:C.donor,donor_prefix:C.donorPrefix,current_prefix:C.prefix,
 operations:load("R6:programDerivations"),source_only:true,programs_invoked:0,old_validators_replayed:0,decoder_invocations:0,subject_calls:0,original_requests:0});
 return {contract:desc("decoder/new_source_contract.json"),projection:desc("decoder/role_projection.json"),intake:desc("original_intake_binding_contract.json"),derivations:desc("metadata/repair6_program_source_derivations.json")};
};