function makePackingPlan(donor, state, cfg, full, protocolFiles, H) {
 if(!full.accepted)throw Error("Actual Parity FULL required");
 const cp=x=>JSON.parse(JSON.stringify(x)),rename=s=>s.split("Batch31SymbolEightParity0001").join(cfg.name).split("batch31_symbol_eight_parity_0001").join(cfg.slug).split("batch31-symbol-eight-parity-0001").join(cfg.dash);
 const files={...protocolFiles};
 const plan=JSON.parse(rename(JSON.stringify(donor.plan)));
 Object.assign(plan,{
 schema:"p196-batch31-symbol-eight-parity-packing-0001-first-compile-plan-v1",
 status:"BOUND_EXACT_CORE_AND_PARITY_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION",
 repository:"taco-jpg/p196-algorithm",package:cfg.package,branch:cfg.branch,workflow_path:cfg.workflow_path,module:cfg.module,module_count:1,
 endpoint_count:10,endpoints:cfg.endpoints,source_sha256:cfg.source.sha256,source_git_blob:cfg.source.git_blob,source_bytes:cfg.source.bytes,
 compile_preparation_commit:cfg.source_commit,parent_source_prefix:cfg.source_prefix,parent_source_files:8,parent_source_inventory_sha256:files["history/parent_source_inventory.json"].pin.sha256,
 accepted_dependencies:14,required_dependencies:14,pending_full_dependencies:0,target_closure:15,physical_import_paths:28,
 protected_paths:state.counts.protected_paths,distinct_payloads:state.counts.distinct_payloads,
 prospective_compile_protection_entries:state.counts.compile_protections,prospective_official_protection_entries:state.counts.official_protections,
 checkout_payload_count:state.counts.checkout_payload_count,checkout_payload_bytes:state.counts.checkout_payload_bytes,
 checkout_maximum_payload_bytes:state.counts.checkout_maximum_payload_bytes,checkout_payload_tree:state.counts.checkout_payload_tree,
 source_api_review_pending:false,direct_full_acceptance_pending:false,source_api_review_commit:cfg.source_commit,Root_source_API_commit:cfg.source_commit,
 required_review_status:"PASS_BATCH31_SYMBOL_EIGHT_PARITY_PACKING_0001_HOSTED_FIRST_COMPILE_AND_OFFICIAL_PACKET",
 required_compile_status:"PASS_BATCH31_SYMBOL_EIGHT_PARITY_PACKING_0001_FIRST_COMPILE_SOURCE",
 required_decoder_status:"PASS_BATCH31_SYMBOL_EIGHT_PARITY_PACKING_0001_OWNED_COMPILE_AND_OFFICIAL_STDOUT_DECODER_SOURCE",
 dispatch_schema:"p196-batch31-symbol-eight-parity-packing-0001-first-compile-official-dispatch-v1",
 planned_fresh_endpoint_count:10,target_axiom_print_commands:10,
 fresh_imported_audit_query:"import "+cfg.module+"\n"+cfg.endpoints.map(e=>"#print axioms "+e+"\n").join(""),
 current_source_API_schema:cfg.source_API.schema,current_Root_source_API_schema:cfg.Root_source_API.schema,
 prospective_current_source_API_required_status:cfg.source_API.status,current_source_API_required_status:cfg.source_API.status,
 current_Root_source_API_required_status:cfg.Root_source_API.status,
 source_API_Page_binding:state.source_API_binding,Root_source_API_Page_binding:state.Root_source_API_binding,
 parity_FULL_commit:full.commit,parity_FULL_review_sha256:full.pin.sha256,parity_dependency_source:cp(cfg.parity_source),parity_dependency_object:cp(cfg.parity_object),
 inherited_Core13_source_object_pairs_unchanged:true,additional_accepted_Parity_pair:true,accepted_source_object_pairs_unchanged:true,
 donor_operations:{commit:cfg.donor.commit,tree:"c19fa3a02501d89155ceb902adaabf8960a13f4a",
 prefix:"reproduction/actual196_candidate110_split21_41ada/batch31_symbol_eight_parity_0001/hosted_first_compile",
 independent_operations_commit:cfg.donor.independent_review_commit,Root_operations_commit:"50beff09b25347e4afaa23e178f7b3e9ec01d83c",
 operations_record:cp(cfg.donor.operations_record),decoder_record:cp(cfg.donor.decoder_record),adopted_comparisons:1248,adopted_unreplayed:true},
 materialized_remaining_controls:{immediate_donor:cfg.donor.commit,programs:10,official_helper_unchanged:true,accepted_controls_adopted_without_reexecution:true,old_control_executions:0},
 current_mathematical_scope:{kind:"GENERIC_NAT_PACKING_AND_TERMINAL_PARITY",arbitrary_Nat_labels:true,base_range_hypotheses_explicit:true,
 canonical_DFA_binding_required_for_this_source:false,canonical_DFA_binding_established:false,numeric_encoding_bridge_included:false,
 terminal_labels_or_safe_closed_monitor_established:false,physical_step_claim:false,P196:"UNRESOLVED"},
 compiler_calls:0,checker_calls:0,decoder_calls:0,original_requests:0,workflow_activations:0,ref_mutations:0,
 actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_compile_receipt:null,actual_object:null,actual_kernel_receipt:null,actual_axiom_receipt:null,
 execution_authorized:false,target_compiled:false,full_kernel_acceptance:false,activation_owner:"Root"
 });
 const fields={...donor.plan_field_files,parity_FULL_review_sha256:"reference/accepted_parity_FULL.json"};
 for(const [field,path]of Object.entries(fields)){
  if(!files[path])throw Error("Missing plan supplier "+path);
  plan[field]=files[path].pin.sha256;
 }
 plan.first_attempt_budget_sha256=files["metadata/first_attempt_budget.json"].pin.sha256;
 plan.compile_source_files=Object.entries(files).filter(([p])=>p.startsWith("compile_source/")).map(([p,f])=>({path:p.slice("compile_source/".length),...f.pin})).sort((a,b)=>a.path.localeCompare(b.path));
 if(plan.compile_source_files.length!==7)throw Error("Exact seven current compile materializations");
 const decoder=JSON.parse(files["owned_decoder/binding_contract.json"].raw);
 plan.owned_stdout_decoder=cp(decoder.decoder);
 plan.stdout_diagnostic={...plan.stdout_diagnostic,source:"print_retained_diagnostics.py",sha256:files["print_retained_diagnostics.py"].pin.sha256};
 const raw=JSON.stringify(plan,null,2)+"\n";files["plan.json"]={raw,pin:H.pinText(raw),data:plan};
 return {files,plan,plan_field_files:fields};
}