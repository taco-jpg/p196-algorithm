function finalizeMixedProgramsAndPlan(S,D,H,helpersSource) {
 const U=eval("("+helpersSource+")")(S,D,H),C=S.constants,clean=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
 U.need(S.genuine_full_imports===42&&S.seeded_FULL?.genuine_full===true,"Both genuine direct FULL records bound");
 U.need(!S.completed_stages.includes("H_FINAL_CURRENT_PROGRAMS_AND_PLAN"),"Only new final source construction");
 const old=p=>D.bodies[D.mapping[p]?.git_blob],read=p=>U.raw(p);
 const parent=JSON.parse(read("history/parent_source_inventory.json")),priorParent=S.parent_inventory_pin;
 U.json("history/mixed_seeded_preparation/parent_inventory_selector_finding.json",{
   schema:"p196-source-only-current-consumer-finding-v1",status:"RESOLVED_BEFORE_ACTIVATION",input:priorParent,
   coordinator_consumes:["commit","prefix"],prepared_metadata_fields:["source_commit","source_prefix"],
   issue:"The existing inert parent inventory used source_commit/source_prefix, while the current coordinator consumes commit/prefix.",
   correction:"Add exact commit/prefix aliases; preserve all eight original rows and original metadata in history.",
   actual_runtime_failure_observed:false,subject_calls:0,source_proof_changes:0});
 U.alias("history/mixed_seeded_preparation/parent_source_inventory_before_selector_aliases.json",priorParent);
 parent.commit=parent.source_commit;parent.prefix=parent.source_prefix;
 S.parent_inventory_pin=U.json("history/parent_source_inventory.json",parent);
 U.check("new_current_parent_inventory_consumer_aliases",parent.commit===C.source_commit&&parent.prefix===C.source_prefix&&parent.files.length===8,
   {before:priorParent,after:S.parent_inventory_pin,source_rows_modified:false});
 const shape=JSON.parse(old("expected_official_protection_shape.json"));
 const fixed=JSON.parse(read("compile_source/harness/execution_inputs.json")).protected_files;
 const bound=shape.newly_bound_paths.map(r=>({...r,path:U.rename(r.path),actual_sha256:null,actual_bytes:null}));
 const allPaths=[...fixed.map(r=>r.path),...bound.map(r=>r.path)];
 U.check("new_current_official_protection_path_union",
   bound.length===23&&allPaths.length===new Set(allPaths).size&&fixed.length===S.counts.protected_paths,
   {restored:fixed.length,new_bound_paths:bound.length,complete_protections:allPaths.length});
 S.counts.official_protections=allPaths.length;
 S.protection_shape_pin=U.json("expected_official_protection_shape.json",{
   schema:"p196-native-seeded-learner-trace-expected-original-verification-protection-shape-v1",source_only:true,
   original_fixed_files:fixed,newly_bound_paths:bound,original_fixed_count:fixed.length,newly_bound_count:bound.length,
   expected_complete_count:allPaths.length,workspace_is_symbolic_until_original_predecode_binding:true,actual_proof_calls:0});
 const replacements={
   "__MIXED_ACCEPTED_IMPORTS_SHA256__":S.accepted_imports_pin.sha256,
   "__MIXED_EXECUTION_INPUTS_SHA256__":S.execution_inputs_pin.sha256,
   "__MIXED_PROTECTED_PATHS__":String(S.counts.protected_paths),
   "__MIXED_COMPILE_PROTECTIONS__":String(S.counts.compile_protections),
   "__MIXED_OFFICIAL_PROTECTIONS__":String(S.counts.official_protections),
   "__MIXED_REQUIREMENTS_SHA256__":S.requirements_pin.sha256,
   "__MIXED_CHECKOUT_INDEX_SHA256__":S.checkout_index_pin.sha256,
   "__MIXED_CHECKOUT_INDEX_BYTES__":String(S.checkout_index_pin.bytes),
   "__MIXED_CHECKOUT_TREE__":JSON.parse(read("checkout_payload_index.json")).git_tree,
   "__MIXED_CHECKOUT_COUNT__":String(S.counts.checkout_payloads),
   "__MIXED_CHECKOUT_BYTES__":String(S.counts.checkout_bytes),
   "__MIXED_CHECKOUT_MAXIMUM_BYTES__":String(S.counts.checkout_maximum),
   "__MIXED_DISTINCT_PAYLOADS__":String(S.counts.distinct_payloads)
 };
 const finalFromTemplate=(out,input,extra,tag)=>{
   const before=read(input),pairs=Object.entries({...replacements,...(extra||{})}).map(([from,to])=>[from,to]);
   const pin=U.derive(out,pairs,{baseRaw:before,basePin:S.mapping[input],tag});
   U.need(!/__MIXED_[A-Z0-9_]+__/.test(S.bodies[pin.git_blob]),"No unresolved current program token "+out);return pin;
 };
 S.harness_pin=finalFromTemplate("compile_source/harness/compile_new_module.py","templates/compile_new_module.py",null,"final_compile_harness");
 const contract=JSON.parse(U.rename(old("compile_source/first_compile_contract.json")));
 Object.assign(contract,{
   status:"FROZEN_REVIEWED_SEEDED_LEARNER_TRACE_SOURCE_ALL_IMPORTS_FULL",
   accepted_dependencies:42,required_dependencies:42,pending_full_dependencies:0,target_closure:43,
   module:C.module,module_count:1,endpoint_count:3,endpoints:U.clone(S.endpoints),protected_paths:S.counts.protected_paths,
   prospective_compile_protection_entries:S.counts.compile_protections,accepted_import_receipt_sha256:S.accepted_imports_pin.sha256,
   requirements_sha256:S.requirements_pin.sha256,execution_inputs_sha256:S.execution_inputs_pin.sha256,
   inventory_sha256:S.inventory_pin.sha256,endpoint_plan_sha256:S.endpoint_pin.sha256,harness_sha256:S.harness_pin.sha256,
   source_boundary_commit:C.source_commit,source_sha256:S.source_pin.sha256,source_bytes:S.source_pin.bytes,source_git_blob:S.source_pin.git_blob,
   source_review_sha256:S.api_pin.sha256,source_review_status:S.source_API.status,source_Root_API_adoption_sha256:S.Root_API_pin.sha256,
   source_API_request_sha256:S.mapping["reference/current_mixed_inputs/review_request.json"].sha256,
   source_api_review_pending:false,direct_full_acceptance_pending:false,
   seeded_full_acceptance_sha256:S.seeded_FULL.sha256,sample_unit_full_acceptance_sha256:S.available_direct_FULL.sha256,
   dependency_union_sha256:S.prospective_inventory_pin.sha256,current_source_repair:"MIXED_THREE_QUALIFIED_CLOSED_BINDERS",
   compiler_timeout_seconds:60,address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,warning_as_error:true,
   subsequent_same_object_kernel_calls:1,subsequent_fresh_imported_axiom_invocations:1,subsequent_fresh_imported_endpoint_count:3,
   source_only:true,execution_authorized:false,compiler_calls:0,checker_calls:0,old_import_compiles:0,old_import_replays:0
 });
 contract.historical_donor_direct_FULL_fields={constructor_full_acceptance_sha256:contract.constructor_full_acceptance_sha256,
   finite_trace_full_acceptance_sha256:contract.finite_trace_full_acceptance_sha256};
 delete contract.constructor_full_acceptance_sha256;delete contract.finite_trace_full_acceptance_sha256;
 S.compile_contract_pin=U.json("compile_source/first_compile_contract.json",contract);
 S.installer_pin=finalFromTemplate("install_new_source.py","templates/install_new_source.py",{"__MIXED_COMPILE_CONTRACT_SHA256__":S.compile_contract_pin.sha256},"final_installer");
 S.restorer_pin=finalFromTemplate("restore_inputs.py","templates/restore_inputs.py",null,"final_restorer");
 const guardBefore=read("templates/require_actual_dependencies.py"),oldFullLine=guardBefore.split("\n").find(l=>l.startsWith("FULLS = "));
 U.need(!!oldFullLine,"Retained explicit FULL descriptors line");
 S.guard_pin=U.derive("require_actual_dependencies.py",[
   [oldFullLine,"FULLS = "+U.py(S.direct_FULLs),1],
   ["__MIXED_COUNTS__",U.py(S.counts),1]
 ],{baseRaw:guardBefore,basePin:S.mapping["templates/require_actual_dependencies.py"],tag:"final_genuine_FULL_dependency_guard"});
 U.need(!/__MIXED_[A-Z0-9_]+__/.test(read("require_actual_dependencies.py")),"No unresolved current guard token");
 S.wrapper_pin=finalFromTemplate("official/run_same_object.py","templates/run_same_object.py",null,"final_same_object_wrapper");
 U.alias("owned_decoder/decode_owned_original.js",S.pending_decoder_pin);
 U.alias("print_retained_diagnostics.py",S.pending_producer_pin);
 const decoder=JSON.parse(read("templates/owned_decoder/binding_contract.json"));
 Object.assign(decoder,{status:"FROZEN_CURRENT_MIXED_37_ROLE_DECODER_SOURCE_PENDING_INDEPENDENT_REVIEW",
   decoder:S.mapping["owned_decoder/decode_owned_original.js"],producer:S.mapping["print_retained_diagnostics.py"],
   preparation_complete:true,execution_authorized:false,current_genuine_Seeded_FULL:{commit:S.seeded_FULL.commit,...clean(S.seeded_FULL)},
   current_genuine_SampleUnit_FULL:{commit:S.available_direct_FULL.commit,...clean(S.available_direct_FULL)},
   current_plan:null,current_source_manifest:null,current_operations_commit:null,
   current_plan_binding:"Exact final plan digest is required in the separate current decoder review and activation dispatch; it is excluded from this contract to avoid a hash cycle."});
 decoder.scope={module:C.module,source:clean(S.source_pin),endpoint_count:3,endpoints:U.clone(S.endpoints),
   accepted_dependencies:42,prospective_dependencies:42,prospective_target_closure:43,current_genuine_FULL_dependencies:42,pending_FULL_dependencies:0};
 S.decoder_contract_pin=U.json("owned_decoder/binding_contract.json",decoder);
 const stdout=JSON.parse(read("templates/stdout_export_contract.json"));
 Object.assign(stdout,{status:"FROZEN_CURRENT_MIXED_STDOUT_EXPORT_SOURCE_PENDING_INDEPENDENT_REVIEW",producer:S.mapping["print_retained_diagnostics.py"],
   preparation_complete:true,execution_authorized:false,current_genuine_FULL_dependencies:42});
 S.stdout_contract_pin=U.json("stdout_export_contract.json",stdout);
 const budget=JSON.parse(read("templates/stdout_budget.json"));budget.preparation_complete=true;budget.execution_authorized=false;
 S.stdout_budget_pin=U.json("stdout_budget.json",budget);
 const intake=JSON.parse(U.rename(old("original_intake_contract.json")));
 Object.assign(intake,{schema:"p196-native-seeded-learner-trace-first-compile-official-original-intake-v1",
   status:"ALL_FUTURE_ACTUAL_BINDINGS_UNBOUND",owner:"Root",decoder:{...S.mapping["owned_decoder/decode_owned_original.js"],function:"decodeNativeSeededLearnerTraceOwnedCompileAndOfficialDiagnostics"},
   producer:S.mapping["print_retained_diagnostics.py"],protocol:decoder.protocol,role_count:37,expected_success_exports:34,
   current_source_repair:"MIXED_THREE_QUALIFIED_CLOSED_BINDERS",module:C.module,source:clean(S.source_pin),endpoint_count:3,endpoints:U.clone(S.endpoints),
   branch:C.branch,workflow_path:C.workflow,actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_attempt:null,actual_workspace:null,
   configured_expected_provider_workspace:"/home/runner/work/p196-algorithm/p196-algorithm",raw_log:null,artifact:null,
   bounded_predecoder_metadata_gate:{whole_original_UTF8_bytes_SHA256_Git_before_headers:true,maximum_headers:2,maximum_header_bytes_each:8192,
     kind_key_order_independent:true,payload_chunks_or_terminal_inspected:false,
     scope:"Header 1 binds the configured 37-role protocol metadata; header 2 binds only its first ordered role. Full payload and remaining roles belong only to Root's one later reviewed decoder invocation."},
   preparation_complete:true,execution_authorized:false});
 intake.historical_donor_closed_intake=intake.previous_original_and_decoder_permanently_closed;
 delete intake.previous_original_and_decoder_permanently_closed;
 intake.sequence=[
   "Independently accept this exact current operations packet and its decoder source before Root activation.",
   "Bind the genuine first push source/run/job/attempt and current reviewed parent before Root's sole original log request.",
   "Root acquires the whole original once, saves all raw UTF-8 bytes, then hashes complete bytes/SHA256/Git before protocol parsing.",
   "Independent saved-raw review checks whole identity, then at most two headers of at most 8192 bytes each, accepting kind-key order independence and no payload/terminal inspection.",
   "Root invokes the frozen current decoder once only after the independent bounded-header gate; save every decoded export before semantic review.",
   "Independently review actual strict compile, same-object kernel, fresh three-endpoint audit and closed original counters. Do not infer mathematical success from provider metadata."
 ];
 S.intake_contract_pin=U.json("original_intake_contract.json",intake);
 const plan=JSON.parse(read("templates/plan.json"));
 Object.assign(plan,{
   status:"BOUND_42_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION",
   accepted_dependencies:42,required_dependencies:42,pending_full_dependencies:0,target_closure:43,physical_import_paths:84,
   protected_paths:S.counts.protected_paths,distinct_payloads:S.counts.distinct_payloads,
   prospective_compile_protection_entries:S.counts.compile_protections,prospective_official_protection_entries:S.counts.official_protections,
   checkout_payload_count:S.counts.checkout_payloads,checkout_payload_bytes:S.counts.checkout_bytes,
   checkout_maximum_payload_bytes:S.counts.checkout_maximum,checkout_payload_tree:JSON.parse(read("checkout_payload_index.json")).git_tree,
   parent_source_inventory_sha256:S.parent_inventory_pin.sha256,
   restorer_sha256:S.restorer_pin.sha256,installer_sha256:S.installer_pin.sha256,requirements_sha256:S.requirements_pin.sha256,
   harness_sha256:S.harness_pin.sha256,execution_inputs_sha256:S.execution_inputs_pin.sha256,workflow_sha256:S.mapping["workflow.yml.draft"].sha256,
   dependency_guard_sha256:S.guard_pin.sha256,compile_contract_sha256:S.compile_contract_pin.sha256,
   inventory_sha256:S.inventory_pin.sha256,accepted_import_receipt_sha256:S.accepted_imports_pin.sha256,
   checkout_payload_index_sha256:S.checkout_index_pin.sha256,checkout_transport_contract_sha256:S.checkout_transport_pin.sha256,
   restoration_additions_sha256:S.restoration_additions_pin.sha256,official_wrapper_sha256:S.wrapper_pin.sha256,
   official_helper_sha256:S.mapping["official/replay_owned_module.py"].sha256,
   stdout_producer_sha256:S.mapping["print_retained_diagnostics.py"].sha256,
   owned_decoder_source_sha256:S.mapping["owned_decoder/decode_owned_original.js"].sha256,owned_decoder_contract_sha256:S.decoder_contract_pin.sha256,
   expected_official_protection_shape_sha256:S.protection_shape_pin.sha256,
   seeded_full_acceptance_sha256:S.seeded_FULL.sha256,sample_unit_full_acceptance_sha256:S.available_direct_FULL.sha256,
   direct_full_acceptance_pending:false,source_api_review_pending:false,current_source_only:true,source_only:true,
   source_only_revision:"CURRENT_MIXED_ALL_42_IMPORTS_GENUINE_ROOT_FULL",preparation_complete:true,execution_authorized:false,active_dispatch:null,
   planned_fresh_endpoint_count:3,endpoint_count:3,endpoints:U.clone(S.endpoints),source_Root_API_adoption_sha256:S.Root_API_pin.sha256,
   current_direct_FULL:S.direct_FULLs.map(d=>({module:d.module,commit:d.commit,...clean(d)}))
 });
 const compilePaths=["first_compile_contract.json","harness/compile_new_module.py","harness/endpoint_plan.json","harness/execution_inputs.json",
   "harness/import_inventory.json","independent_source_API_review.json","NativeSeededLearnerTrace.lean.txt"];
 plan.compile_source_files=compilePaths.map(path=>{const p=S.mapping["compile_source/"+path];U.need(!!p,"Current compile input "+path);return{path,bytes:p.bytes,sha256:p.sha256};});
 S.plan_pin=U.json("plan.json",plan);
 S.coordinator_pin=finalFromTemplate("run_first_compile.py","templates/run_first_compile.py",{
   "__MIXED_CURRENT_PLAN_SHA256__":S.plan_pin.sha256,
   "seeded_edge_trace_current_accepted_dependencies":"mixed_seeded_learner_trace_current_accepted_dependencies"
 },"final_current_plan_coordinator");
 const programs=["run_first_compile.py","official/run_same_object.py","require_actual_dependencies.py","restore_inputs.py","install_new_source.py","compile_source/harness/compile_new_module.py"];
 U.check("new_final_Mixed_program_literals_are_bound",programs.every(p=>!/__MIXED_[A-Z0-9_]+__/.test(read(p)))&&
   read("run_first_compile.py").includes("'"+plan.status+"'")&&read("official/run_same_object.py").includes("'"+C.required_ops_status+"'")&&
   read("compile_source/harness/compile_new_module.py").includes("len(rows)!=84")&&
   read("run_first_compile.py").includes("'accepted_dependencies': 42")&&
   read("restore_inputs.py").includes("'source_object_import_pairs': 42"),
   {programs:programs.map(p=>S.mapping[p]),plan:S.plan_pin,current_counts:S.counts,subject_program_evaluations:0});
 S.current_plan=plan;S.preparation_complete=false;
 U.json("metadata/mixed_seeded_constructor/derived_counts.json",{schema:"p196-current-mixed-counts-v1",...S.counts,
   inherited_paths:123,inherited_payload_locators:120,inherited_checkout_payloads:90,
   exact_own_bound_paths:bound.map(r=>r.path),requirements:S.requirements_pin,checkout_index:S.checkout_index_pin,
   source_only:true,actual_restoration_calls:0,actual_compile_calls:0});
 S.completed_stages.push("H_FINAL_CURRENT_PROGRAMS_AND_PLAN");
 return S;
}