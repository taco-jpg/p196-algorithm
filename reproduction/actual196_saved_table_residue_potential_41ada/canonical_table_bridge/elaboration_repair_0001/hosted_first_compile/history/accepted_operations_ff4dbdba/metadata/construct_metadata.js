function buildMetadata(S,D,I,H,U){
 const{put,pin,clone,ren,patch,patchIf}=U,c=S.counts;
 const prior=D["plan.json"].value;
 const donor={commit:"99ea2f856167ff5b5744c20fc12e7b39f6968a49",prefix:prior.package,source_manifest:D["source_manifest.json"].pin,
  Root_operations_review_commit:"bec37d5abe58ba7e0c89ad961417dd47f788a3ab",
  operations_review:D["accepted_operations_review.json"].pin,decoder_review:D["accepted_decoder_review.json"].pin,
  Root_FULL_commit:"2373d53476c735941d79b3a6795c1d7b9c4d4098",Root_FULL:I["Residue_Root_FULL.json"].pin,
  old_source_operations_checks_adopted:749,old_validator_replays:0,old_proof_replays:0};
 S.donor=donor;
 const extraPins=[
 [I["Residue_Root_FULL.json"].value.source,S.source],
 [{sha256:prior.source_api_review_sha256,git_blob:"5d5a3178e03d4dd89cb7e3447ff473cedfcc0513",bytes:7602},I["Root_source_API_review.json"].pin],
 [{sha256:prior.source_Root_API_adoption_sha256,git_blob:"d9adf6d5e78b32c446541b44655c539b4e4a5094",bytes:6770},I["Root_source_API_review.json"].pin],
 [{sha256:prior.source_api_evidence_sha256,git_blob:"12517bb41dbcee2f282400d25ef98240c2b5aed8",bytes:5892},I["source_API_evidence.json"].pin]];
 const numberKeys={
 accepted_dependencies:14,required_dependencies:14,accepted_dependency_modules:14,complete_target_closure:15,
 accepted_imports:14,total_closure:15,target_closure:15,prospective_target_closure:15,current_accepted_dependencies:14,
 current_genuine_FULL_dependencies:14,physical_import_paths:28,protected_paths:40,restored_paths:40,restoration_paths:40,
 distinct_payloads:39,payload_locators:39,compile_protections:41,official_protections:63,prospective_compile_protections:41,
 prospective_official_protections:63,prospective_compile_protection_entries:41,prospective_official_protection_entries:63,
 checkout_payload_count:24,checkout_payloads:24,checkout_payload_bytes:c.checkout_bytes,checkout_bytes:c.checkout_bytes,
 checkout_maximum_payload_bytes:c.checkout_max,source_bytes:S.source.bytes,endpoint_count:4,ordered_endpoint_count:4,
 planned_fresh_endpoint_count:4,target_axiom_print_commands:4};
 const commits={[prior.compile_preparation_commit]:S.sourceCommit,[prior.Root_source_API_commit]:S.RootCommit};
 function cur(x,k=""){
  if(k in numberKeys&&typeof x==="number")return numberKeys[k];
  if(k==="endpoints"&&Array.isArray(x)&&x.every(y=>typeof y==="string"))return clone(S.ep);
  const pins=[...Object.entries(S.raws).filter(([n])=>D[n]).map(([n,v])=>[D[n].pin,v.pin]),...extraPins];
  if(typeof x==="string"){
    if(commits[x])return commits[x];
    for(const[a,b]of pins){if(x===a.sha256)return b.sha256;if(x===a.git_blob)return b.git_blob;}
    if(x===prior.checkout_payload_tree)return S.checkout_tree;
    let r=ren(x).replaceAll("p196.saved_table_residue_potential.","p196.saved_table_canonical_path.").replaceAll("BOUND_13_FULL_IMPORTS","BOUND_14_FULL_IMPORTS");
    return r;
  }
  if(Array.isArray(x))return x.map(v=>cur(v));
  if(x&&typeof x==="object"){
    const y={};for(const[a,b]of Object.entries(x))y[a]=cur(b,a);
    for(const[a,b]of pins)if(x.sha256===a.sha256){if("bytes"in y)y.bytes=b.bytes;if("git_blob"in y)y.git_blob=b.git_blob;}
    return y;
  }return x;
 }
 // All current metadata derives from actual donor values. Historical donor/API records remain raw aliases.
 for(const path of ["owned_decoder/role_projection.json","stdout_export_contract.json","owned_decoder/binding_contract.json","original_intake_contract.json"]){
  const v=cur(D[path].value);
  if(path==="owned_decoder/binding_contract.json"){v.accepted_donor=donor;v.reviewed_immediate_template=donor;}
  if(path==="original_intake_contract.json")v.sequence=v.sequence.map(x=>x.replace("fresh two-endpoint audit","fresh four-endpoint audit"));
  put(path,v);
 }
 const sourceAPI={source_commit:S.sourceCommit,independent_Root_review:I["Root_source_API_review.json"].pin,
   API_evidence:I["source_API_evidence.json"].pin,unchanged_historical_records:true,replayed:0,
   historical_accepted_imports:13,historical_pending_imports:1,current_Residue_FULL_resolves_pending:true};
 const rootAPI={commit:S.RootCommit,record:I["Root_source_API_review.json"].pin,new_Root_metadata_checks:46,replayed:0};
 S.sourceAPI=sourceAPI;S.rootAPI=rootAPI;
 const scope=cur(D["scope_and_acceptance_contract.json"].value);
 Object.assign(scope,{source_API:sourceAPI,Root_source_API:rootAPI,
 mathematical_scope:"For a supplied saved Path beginning at initial ID 0 or 1 and a matching saved terminal, derive canonical Ready and exact stepWord output, then transfer the accepted residue identity. No arbitrary-word path existence, invariant witness, original196 trace authenticity, or P196 resolution.",
 source_commit:S.sourceCommit});
 put("scope_and_acceptance_contract.json",scope);S.mathematical_scope=scope.mathematical_scope;
 const budget={schema:"p196.saved_table_canonical_path.first_attempt_budget.v1",status:"SOURCE_ONLY_UNMEASURED_BOUNDED_FIRST_ATTEMPT",
 source:S.source,retained_workload:{ordered_public_endpoints:4,structural_table_equalities:2,old_structural_comparisons_replayed:0,
 accepted_imports:14},first_compile_timeout_seconds:120,same_object_kernel_timeout_seconds:120,fresh_four_endpoint_audit_timeout_seconds:60,
 scheduled_proof_stage_budget_seconds:300,compile_child_outer_timeout_seconds:240,official_child_outer_timeout_seconds:300,
 address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,warning_as_error:true,
 source_maxHeartbeats_unchanged:4000000,source_maxRecDepth_unchanged:10000,
 rationale:"Exact Root source/API resource proposal for the unchanged 13142-byte canonical bridge. Structural rfl reduction remains unmeasured; no target, profiling, accepted proof or finite predicate was evaluated.",
 profiling_calls:0,prior_proof_replays:0,source_execution_calls:0,actual_duration:null};
 put("metadata/first_attempt_budget.json",budget);
 const boundary=cur(D["source_only_boundary.json"].value);
 Object.assign(boundary,{source_API:sourceAPI,Root_source_API:rootAPI,reviewed_template:donor});
 put("source_only_boundary.json",boundary);
 const plan=cur(prior);
 Object.assign(plan,{compile_preparation_commit:S.sourceCommit,parent_source_prefix:S.sourcePrefix,parent_source_files:29,
 parent_source_inventory_sha256:pin("history/parent_source_inventory.json").sha256,source_API_roles_alias_one_exact_Root_record:true,
 source_api_review_commit:S.RootCommit,source_api_evidence_commit:S.sourceCommit,
 source_API_snapshot_pending_imports_resolved_by_genuine_Residue_FULL:true,
 accepted_source_object_pairs_unchanged:true,new_accepted_dependency:"P196.FoldedDFAMonitor.NativeRefinements.SavedTableResiduePotential0001",
 donor_operations:{accepted_immediate:donor,prior_inert_preparation:"877946d654ecf5770dbb69c36d4c308431e6cc0f",old_validator_replays:0,old_proof_replays:0},
 reviewed_immediate_template:donor,mathematical_source_scope:S.mathematical_scope,
 fresh_imported_audit_query:"import "+S.module+"\n"+S.ep.map(x=>"#print axioms "+x).join("\n")+"\n"});
 plan.compile_source_files=prior.compile_source_files.map(x=>{const path=ren(x.path),n="compile_source/"+path;return{path,...pin(n)};});
 put("plan.json",plan);
 patch("run_first_compile.py",prior===undefined?"":D["plan.json"].pin.sha256,pin("plan.json").sha256,1,"final current plan digest");
 const dispatch=cur(D["activation_dispatch_contract.json"].value);
 put("activation_dispatch_contract.json",dispatch);
 const named=cur(D["metadata/named_dispatch_fields.json"].value);
 named.schema="p196-canonical-bridge-named-dispatch-fields-v1";named.source=pin("run_first_compile.py");
 put("metadata/named_dispatch_fields.json",named);
 S.currentize_definition=cur.toString();
 S.outer_requests_pending={ops:cur(D["review_request.json"].value),decoder:cur(D["owned_decoder/review_request.json"].value)};
 S.outer_requests_pending.ops.Root_source_API_record=I["Root_source_API_review.json"].pin;
 S.outer_requests_pending.ops.Root_source_API_commit=S.RootCommit;
 S.outer_requests_pending.ops.scope=S.mathematical_scope;
 S.outer_requests_pending.ops.exact_derivations={path:"metadata/exact_program_derivations.json",programs:10,unchanged_generic_replay_helper:true};
 S.outer_requests_pending.ops.current_source_comparisons=null;
 S.outer_requests_pending.decoder.exact_derivation={path:"metadata/exact_program_derivations.json",source_only:true};
 S.outer_requests_pending.ops.required_review_fields.parent_source_prefix=S.sourcePrefix;
 S.outer_requests_pending.ops.required_review_fields.parent_source_files=29;
 S.outer_requests_pending.ops.required_review_fields.workflow_covers_exact_parent_source_inventory=true;
 S.outer_requests_pending.ops.required_review_fields.base_13_import_receipt_preserved=true;
 S.outer_requests_pending.ops.required_review_fields.Residue_FULL_commit="2373d53476c735941d79b3a6795c1d7b9c4d4098";
 S.outer_requests_pending.ops.required_review_fields.Residue_source_sha256=I["Residue_Root_FULL.json"].value.source.sha256;
 S.outer_requests_pending.ops.required_review_fields.Residue_object_sha256=I["Residue_Root_FULL.json"].value.object.sha256;
 return S;
}