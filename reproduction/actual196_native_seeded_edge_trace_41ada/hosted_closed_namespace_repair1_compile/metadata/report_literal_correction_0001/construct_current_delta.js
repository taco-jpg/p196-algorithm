function(S,H,context,findingRaw,findingPin,UFactory) {
 const Q=JSON.parse(JSON.stringify(S));
 Q.repair_base_mapping=JSON.parse(JSON.stringify(S.mapping));Q.repair_checks=[];
 Q.predecessor_operations_commit=context.predecessor;Q.repair_parent_commit=context.base_commit;
 Q.repair_base_tree=context.base_tree;Q.repair_context=context;
 Q.known_git_blobs=[...new Set([...Q.known_git_blobs,...Object.values(S.mapping).map(x=>x.git_blob),findingPin.git_blob])];
 const U=UFactory(Q,S,H),{clone,need,check,alias,json,derive,raw}=U;
 Q.bodies[findingPin.git_blob]=findingRaw;
 Q.finding_pin=alias("history/source_review_findings/report_dependency_literal_0001.json",findingPin);
 Q.plan.source_only_revision="report_import_literal_40_and_runtime_bound_manifest_coverage_0001";
 Q.plan_pin=json("plan.json",Q.plan);
 Q.coordinator_template_pin=derive("run_first_compile.py.template",[
 ["'accepted_dependencies': 38, 'complete_closure': new_closure","'accepted_dependencies': 40, 'complete_closure': new_closure",1]],
 {tag:"report_literal_template"});
 Q.coordinator_pin=derive("run_first_compile.py",[
 ["'accepted_dependencies': 38, 'complete_closure': new_closure","'accepted_dependencies': 40, 'complete_closure': new_closure",1],
 ["PLAN_SHA = '"+S.plan_pin.sha256+"'","PLAN_SHA = '"+Q.plan_pin.sha256+"'",1]],{tag:"report_literal_coordinator"});
 check("corrected_report_matches_current_import_scope",
 Q.plan.accepted_dependencies===40&&raw("run_first_compile.py").includes("'accepted_dependencies': 40, 'complete_closure': new_closure")&&
 !raw("run_first_compile.py").includes("'accepted_dependencies': 38"),
 {imports:40,closure:41,scope:"validate_receipt compiled_only_report",subject_calls:0});
 check("corrected_template_and_coordinator_exact",
 raw("run_first_compile.py.template").replace("__PLAN_SHA256__",Q.plan_pin.sha256)===raw("run_first_compile.py"),
 {template:Q.coordinator_template_pin,coordinator:Q.coordinator_pin,plan:Q.plan_pin});
 Q.report_initial_manifest_rows=clone(Q.coverage.literal_consumers.filter(x=>x.path==="source_manifest.json"));
 need(Q.report_initial_manifest_rows.length===3,"Exactly three independent manifest findings");
 let mi=0,pi=0;
 Q.coverage.literal_consumers=Q.coverage.literal_consumers.map(row=>{
 if(row.path==="source_manifest.json"){
  const next={...row,kind:"RUNTIME_BOUND_SELF_HASH_EXCLUDED",identity:null,
  binding:"The independent review and Root dispatch bind the exact current source_manifest_sha256 at runtime. The manifest excludes its own body from its files list."};
  check("manifest_self_hash_row_"+(++mi),next.identity===null&&next.kind==="RUNTIME_BOUND_SELF_HASH_EXCLUDED",
  {program:row.program,previous_identity:row.identity,current_identity:null});
  return next;
 }
 if(row.path==="plan.json"){
  const next={...row,identity:clone(Q.mapping["plan.json"])};
  check("new_plan_consumer_row_"+(++pi),next.identity.sha256===Q.plan_pin.sha256&&next.identity.git_blob===Q.plan_pin.git_blob,
  {program:row.program,current_identity:next.identity});
  return next;
 }
 return row;
 });
 Q.coverage.source_manifest_self_hash_policy="RUNTIME_BOUND_SELF_HASH_EXCLUDED";
 Q.coverage_pin=json("metadata/seeded_consumer_path_coverage.json",Q.coverage);
 Q.dispatch_contract.digest_bindings.plan_sha256=Q.plan_pin.sha256;
 Q.dispatch_contract.digest_bindings.coordinator_sha256=Q.coordinator_pin.sha256;
 Q.dispatch_bindings.plan_sha256=Q.plan_pin.sha256;Q.dispatch_bindings.coordinator_sha256=Q.coordinator_pin.sha256;
 Q.dispatch_pin=json("activation_dispatch_contract.json",Q.dispatch_contract);
 check("new_dispatch_changes_only_two_dependent_digest_fields",
 Object.entries(S.dispatch_bindings).every(([k,v])=>["plan_sha256","coordinator_sha256"].includes(k)||Q.dispatch_bindings[k]===v)&&
 Q.dispatch_bindings.source_manifest_sha256===null&&Object.keys(Q.dispatch_bindings).length===27,
 {plan:Q.plan_pin.sha256,coordinator:Q.coordinator_pin.sha256,digest_fields:27,source_manifest_sha256:null});
 const unchanged=["compile_source/NativeSeededEdgeTrace.lean.txt","compile_source/harness/import_inventory.json","requirements.json",
 "compile_source/harness/execution_inputs.json","compile_source/harness/compile_new_module.py","install_new_source.py","restore_inputs.py",
 "require_actual_dependencies.py","official/run_same_object.py","official/replay_owned_module.py",
 "owned_decoder/decode_owned_original.js","owned_decoder/binding_contract.json","print_retained_diagnostics.py","workflow.yml.draft"];
 check("Lean_imports_resources_and_other_programs_unchanged",
 unchanged.every(p=>Q.mapping[p].git_blob===S.mapping[p].git_blob)&&JSON.stringify(Q.counts)===JSON.stringify(S.counts)&&
 Q.plan.first_timeout_seconds===60&&Q.plan.official_timeout_per_step===60&&Q.plan.address_space_limit_bytes===8589934592&&
 Q.plan.lean_threads===1&&Q.plan.stack_kib===262144,
 {unchanged_paths:unchanged,source:Q.source_pin,counts:Q.counts,old_checks_replayed:0});
 Q.repair_derivations=Q.derivations.slice(S.derivations.length);
 Q.repair_summary={predecessor:context.predecessor,parent:context.base_commit,literal_before:38,literal_after:40,
 manifest_rows_runtime_bound:mi,plan_rows_updated:pi,new_delta_checks:Q.repair_checks.length,
 current_operational_program_files_changed:2,subject_calls:0,old_checks_replayed:0,activation_calls:0};
 Q.report_repair_stage="A_CURRENT_SOURCE_AND_COVERAGE_CORRECTED";
 return Q;
}