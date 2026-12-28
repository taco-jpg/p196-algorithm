function makePackingPackageMetadata(donor, state, cfg, full, stages, H) {
 const cp=x=>JSON.parse(JSON.stringify(x)),files={...state.files},put=(p,data)=>{const raw=JSON.stringify(data,null,2)+"\n";files[p]={raw,pin:H.pinText(raw),data};return files[p];};
 const c=state.counts,p=state.plan,desc=path=>({path,...files[path].pin});
 const donorMeta={commit:cfg.donor.commit,tree:"c19fa3a02501d89155ceb902adaabf8960a13f4a",
  prefix:"reproduction/actual196_candidate110_split21_41ada/batch31_symbol_eight_parity_0001/hosted_first_compile",
  independent_review_commit:cfg.donor.independent_review_commit,Root_review_commit:"50beff09b25347e4afaa23e178f7b3e9ec01d83c",
  operations_record:cfg.donor.operations_record,decoder_record:cfg.donor.decoder_record,accepted_comparisons:1248,replayed:0};
 const currentPublication=cp(state.contracts.current_publication);
 const scope={schema:"p196.packing8116.scope_and_acceptance.v1",status:"BOUND_EXACT_SOURCE_CURRENT_CONTROLS_REVIEW_PENDING",module:cfg.module,namespace:cfg.namespace,
 source:cfg.source,source_commit:cfg.source_commit,parent_source_prefix:cfg.source_prefix,parent_source_files:8,source_API_commit:cfg.source_commit,Root_source_API_commit:cfg.source_commit,
 imports:14,closure:15,restoration_paths:c.protected_paths,payload_locators:c.distinct_payloads,compile_protection_paths:c.compile_protections,official_protection_paths:c.official_protections,
 checkout_payloads:c.checkout_payload_count,checkout_total_bytes:c.checkout_payload_bytes,checkout_maximum_bytes:c.checkout_maximum_payload_bytes,
 endpoint_count:10,endpoints:cfg.endpoints,compile_seconds:120,kernel_seconds:120,audit_seconds:60,address_space_bytes:8589934592,threads:1,stack_kib:262144,warning_as_error:true,
 helper_byte_identity:files["official/replay_owned_module.py"].pin,wrapper_explicit_limits:{official_kernel_replay:120,imported_axiom_audit:60},
 mathematical_scope:cp(p.current_mathematical_scope),genuine_parity_FULL:{commit:full.commit,...full.pin},
 actual_compiled_object:null,actual_accepted_endpoints:0,full_kernel_acceptance:false,execution_authorized:false,activation_owner:"Root",
 successful_actual_evidence_requires:["one successful strict target compile","same produced object separate kernel receipt","fresh imported ordered ten-endpoint audit under allowance","complete raw source/object/receipts custody","exact before/after protection maps","independent actual review and Root adoption"],
 forbidden_inferences:["Provider success alone is not proof acceptance","Historical source/API pending flags are retained, with the additional import bound by a separate genuine FULL contract","Packed projection does not construct a new Closed/Safe labeling"],
 all_subject_calls:0,P196:"UNRESOLVED"};
 put("scope_and_acceptance_contract.json",scope);
 put("source_only_boundary.json",{schema:"p196.packing8116.source_only_boundary.v1",status:"FROZEN_SOURCE_AND_OPERATIONS_ONLY_UNCOMPILED",source_commit:cfg.source_commit,
 source:cfg.source,module:cfg.module,source_unchanged:true,source_API_distinct_records:true,source_API_roles_alias_one_exact_Root_record:false,
 accepted_dependencies:14,target_closure:15,protected_paths:c.protected_paths,payload_locators:c.distinct_payloads,compile_protections:c.compile_protections,official_protections:c.official_protections,
 ordered_endpoints:cfg.endpoints,counts_adopted_without_recomputation:true,canonical_DFA_claim:false,Closed_Safe_labeling:false,P196:"UNRESOLVED",
 actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_object:null,compiler_calls:0,kernel_calls:0,source_body_calls:0,finite_predicate_calls:0,constructor_calls:0,search_calls:0,
 original_calls:0,observer_calls:0,decoder_calls:0,archive_calls:0,workflow_activations:0,ref_calls:0,full_kernel_acceptance:false,execution_authorized:false,activation_owner:"Root",
 unrelated_closed_scopes_preserved:true,source_API_historical_flags_preserved:true,current_dependency_inventory_separate:true,genuine_parity_FULL:{commit:full.commit,...full.pin}});
 put("metadata/current_api_publication_binding.json",{schema:"p196.packing8116.current_source_API_Git_binding.v1",status:"EXACT_CURRENT_IMMUTABLE_SOURCE_API_AND_PARITY_FULL_BOUND",
 current_publication:currentPublication,independent_source_API:desc("compile_source/independent_source_API_review.json"),Root_source_API:desc("reference/current_Root_source_API_review.json"),
 current_FULL_dependency:{commit:full.commit,record:desc("reference/accepted_parity_FULL.json")},historical_pending_source_API_fields_unchanged:true,old_mathematical_checks_replayed:0,all_subject_calls:0});
 put("metadata/compatibility_contracts.json",{schema:"p196.packing8116.exact_consumed_discriminators.v1",
 source_manifest_schema:"p196-hosted-rolling-pair-residue-memory-0001-source-manifest-v1",accepted_import_receipt_schema:"p196-candidate110-seven-cell-accepted-imports-v1",
 inherited_schema_strings_are_strict_consumed_contracts:true,current_peer_schema:cfg.source_API.schema,current_Root_schema:cfg.Root_source_API.schema,
 current_peer_status:cfg.source_API.status,current_Root_status:cfg.Root_source_API.status,current_requirements_status:"BOUND_EXACT_ACCEPTED_CORE_AND_PARITY_FULL_INPUTS",
 dependency_guard_success_status:"PASS_EXACT_ACCEPTED_CORE_AND_PARITY_IMPORT_BINDING",
 current_source_API_selectors:state.contracts.source_api.required_fields,current_Root_API_selectors:state.contracts.Root_source_api.required_fields,
 current_PARITY_FULL_selectors:state.contracts.accepted_parity,strict_direct_import:cfg.direct_imports,operative_import_pair_paths:28,operative_restoration_paths:c.protected_paths,
 parent_inventory_commit_key:"commit",parent_source_files:8,parent_source_prefix:cfg.source_prefix,source_proof_unchanged:true,current_source_commit:cfg.source_commit,
 old_subject_calls:0,helper_bytes_unchanged:true,wrapper_bound_TIMEOUTS:{official_kernel_replay:120,imported_axiom_audit:60}});
 const dispatch=cp(JSON.parse(donor.files["metadata/named_dispatch_fields.json"].raw));
 dispatch.schema="p196.batch31_symbol_eight_parity_packing0001.named_dispatch_fields.v1";
 for(const row of dispatch.bindings)if(row.path!=="source_manifest.json")row.identity=files[row.path].pin;
 if(dispatch.bindings.length!==27)throw Error("Exact inherited 27 dispatch bindings");
 put("metadata/named_dispatch_fields.json",dispatch);
 put("activation_dispatch_contract.json",{schema:"p196.packing8116.activation_dispatch_contract.v1",status:"INERT_INDEPENDENT_REVIEW_AND_ROOT_ACTIVATION_REQUIRED",
 repository:"taco-jpg/p196-algorithm",package:cfg.package,branch:cfg.branch,workflow_path:cfg.workflow_path,workflow_draft:desc("workflow.yml.draft"),
 source_commit:cfg.source_commit,source:cfg.source,required_review_status:p.required_review_status,required_decoder_status:p.required_decoder_status,dispatch_schema:p.dispatch_schema,mode:p.dispatch_mode,
 bindings:dispatch.bindings,field_count:27,expected_parent_rule:"Actual dispatch expected_parent must equal the independently reviewed immutable operations commit; actual candidate has exactly that sole parent.",
 independent_review_path:"independent_hosted_review.json",actual_dispatch:null,actual_source_commit:null,actual_run_id:null,actual_job_id:null,activation_owner:"Root",
 activation_authorized:false,publication_does_not_activate:true,ref_mutations:0,review_gate_does_not_imply_actual_proof:true});
 const records=[];
 for(const initial of stages.initial){
  const path=initial.path;
  const chain=[initial,...stages.later.filter(r=>r.path===path)];
  const original=donor.files[path],current=files[path];
  files["history/exact_parity_donor/"+path]=original;
  records.push({path,donor:{commit:cfg.donor.commit,path:donorMeta.prefix+"/"+path,...original.pin},current:current.pin,
  unchanged:original.raw===current.raw,stages:chain,
  operation_count:chain.reduce((n,r)=>n+(r.operation_count||0),0),substitution_count:chain.reduce((n,r)=>n+r.operations.reduce((m,o)=>m+o.count,0),0),
  source_only:true,subject_invocations:0});
 }
 const derivations={schema:"p196.packing8116.exact_program_source_derivations.v1",source_only:true,donor:donorMeta,program_count:records.length,
 changed_programs:records.filter(r=>!r.unchanged).length,unchanged_programs:records.filter(r=>r.unchanged).length,
 operation_count:records.reduce((n,r)=>n+r.operation_count,0),substitution_count:records.reduce((n,r)=>n+r.substitution_count,0),
 records,old_validator_or_program_replays:0,subject_invocations:0};
 put("metadata/program_source_derivations.json",derivations);
 return {files,scope,dispatch,derivations,donor_controls:donorMeta};
}