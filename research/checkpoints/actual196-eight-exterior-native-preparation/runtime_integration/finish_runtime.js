"use strict";
function finishEightRuntime(input,built,checks,H) {
 const J=x=>JSON.stringify(x,null,2)+"\n";
 if(checks.checks_failed)throw Error("Failed runtime author checks");
 const files={...built.files};
 files["AUTHOR_CHECKS.json"]=J(checks);
 files["runtime_integration/BOUNDARY_MODELS.json"]=J({schema:"p196-eight-runtime-boundary-models-v1",models:checks.boundary_models,
   qualifications:"Metadata-only acceptance/rejection models, not Python execution, original intake, native replay or mathematical enumeration."});
 files["runtime_integration/SOURCE_AND_PROVIDER_BINDINGS.json"]=J({
   schema:"p196-eight-runtime-source-provider-bindings-v1",
   source_preparation_parent:input.actual_parent,
   exact_original_source_pairs:JSON.parse(files["scope.json"]).targets,
   source_cache_binding:JSON.parse(files["ORIGIN_CACHE_BINDING.json"]),
   provider_union:JSON.parse(files["RESTORATION_CONTRACT.json"]),
   source_or_audit_changes:0,accepted_provider_identity_changes:0,
   current_nine_outcome:null,current_nine_retirement:null,current_controls:null,activation:null,
   qualification:"The source parent preserves the earlier actual EIGHT preparation. It does not establish a future NINE acceptance or activation base."});
 files["runtime_integration/ORIGINAL_GRAFT_BINDINGS.json"]=J({
   schema:"p196-eight-runtime-original-graft-bindings-v1",
   source_parent:input.actual_parent,baseline_prefix:input.baseline.source_prefix,current_prefix:input.prefix,
   actual_original_subtree:input.baseline.current_in_parent_path,
   exact_grafts:input.original_grafts,
   count:111,opaque_or_log_bodies_read:0,
   method:"Existing Git leaves are linked by exact authenticated mode/type/blob/size, without retrieving opaque or saved-log bodies."});
 files["runtime_integration/HISTORICAL_PREPARATION_BINDINGS.json"]=J({
   schema:"p196-eight-runtime-historical-bindings-v1",actual_source_preparation_parent:input.actual_parent,
   baseline_runtime_source:input.baseline.source_core,baseline_runtime_final:input.baseline.final,
   baseline_controller:H(input.baseline.controller),baseline_workflow:H(input.baseline.workflow),
   old_source_preparation_checks:1149,old_binding_checks:23,
   current_author_checks:checks.checks_passed,current_source_changes:0,
   historical_controls_are_current_approvals:false,
   statement:"Earlier SOURCE_CORE_BINDING, source-preparation receipts, RUNTIME_INTEGRATION_PLAN and future-base requirements remain historical exact documents. This new CONTROL_REVIEW_CONTRACT and RUNTIME_CORE binding define the current executable source preparation."});
 files["runtime_integration/PUBLICATION_PLAN.json"]=J({
   schema:"p196-eight-runtime-publication-plan-v1",
   parent:input.actual_parent.sha,actual_parent_metadata:input.actual_parent,
   only_prefix:input.prefix,source_core:null,binding_commit:null,final_commit:null,
   workflow_activation:false,ref_mutations:0,
   runtime_complete:true,source_api_changes:0,existing_provider_intake_performed:false,
   future_nine_outcome:null,future_activation_base:null,
   required_next:"Create immutable source core, authenticate complete tree/readbacks, bind only actual core identity, and obtain fresh current controls after Root supplies an actual receiving base."});
 files["runtime_integration/REPRODUCTION.json"]=J({
   schema:"p196-eight-runtime-reproduction-v1",
   status:"PASS",checks_passed:checks.checks_passed,checks_failed:0,boundary_models:checks.boundary_models.length,
   outputs_before_manifest:Object.keys(files).length+1,
   builder:"runtime_integration/build_runtime.js",checker:"runtime_integration/check_runtime.js",runner:"runtime_integration/reproduce.mjs",
   execution_environment:"Complete saved JavaScript runner, evaluated with an in-memory file interface; no Python or Lean execution.",
   original_endpoint_requests:0,opaque_payload_reads:0,native_executions:0,ref_mutations:0});
 return files;
}
