function buildNN22NilPlan(state,donor,H){
 const s=JSON.parse(JSON.stringify(state)),c=s.config,f=s.files,old=JSON.parse(donor["plan.json"]);
 const replace=x=>typeof x==="string"?x.split(c.donor.prefix).join(c.new_prefix).split(old.parent_source_prefix).join(c.target.source_prefix).split("candidate110_new_negative22/first_compile").join(c.runtime_relative).split("/tmp/p196_candidate110_new_negative22_first_compile_staging").join(c.staging).split("candidate110-new-negative22-first-compile").join("candidate110-new-negative22-final-nil-branch-repair1-compile").split(old.stdout_diagnostic.schema).join(c.protocol):Array.isArray(x)?x.map(replace):x&&typeof x==="object"?Object.fromEntries(Object.entries(x).map(([k,v])=>[k,replace(v)])):x;
 const plan=replace(old);
 Object.assign(plan,{
  package:c.new_prefix,branch:c.branch,workflow_path:c.workflow_path,module:c.target.module,module_count:1,endpoint_count:3,endpoints:c.target.endpoints,
  source_sha256:c.target.source.sha256,source_git_blob:c.target.source.git_blob,source_bytes:c.target.source.bytes,
  compile_preparation_commit:c.target.source_commit,parent_source_prefix:c.target.source_prefix,parent_source_files:s.counts.parent_source_files,
  parent_source_inventory_sha256:f["history/parent_source_inventory.json"].sha256,
  protected_paths:s.counts.protected_paths,distinct_payloads:s.counts.distinct_payloads,
  prospective_compile_protection_entries:s.counts.compile_protections,prospective_official_protection_entries:s.counts.official_protections,
  checkout_payload_count:s.counts.checkout_count,checkout_payload_bytes:s.counts.checkout_bytes,
  checkout_maximum_payload_bytes:s.counts.checkout_maximum,checkout_payload_tree:s.counts.checkout_tree,
  source_api_review_commit:c.independent_source_API.commit,source_api_review_sha256:c.independent_source_API.record.sha256,
  source_preparation_review_sha256:c.independent_source_API.record.sha256,
  Root_source_API_commit:c.Root_source_API.commit,Root_source_api_review_sha256:c.Root_source_API.record.sha256,
  source_Root_API_adoption_sha256:c.Root_source_API.record.sha256,
  old_target_attempts:1,current_source_target_attempts:0,prior_failed_scope:c.prior_failed_attempt,
  prior_failure_verification_sha256:f["reference/prior_closed_compiler_failure.json"].sha256,
  material_source_repair_commit:c.target.source_commit,material_source_repair_sha256:f["reference/current_source_delta.json"].sha256,
  material_source_change_from_previous_attempt:true,
  required_repair_status:"PASS_CANDIDATE110_NEW_NEGATIVE_CONSTRAINTS_FINAL_NIL_BRANCH_REPAIR1_OPERATIONS_SOURCE",
  old_allowances_reopened:false,immediate_accepted_donor:c.donor
 });
 const bindings={
  restorer_sha256:"restore_inputs.py",installer_sha256:"install_new_source.py",requirements_sha256:"requirements.json",
  harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",
  workflow_sha256:"workflow.yml.draft",dependency_guard_sha256:"require_actual_dependencies.py",
  compile_contract_sha256:"compile_source/first_compile_contract.json",endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",
  inventory_sha256:"compile_source/harness/import_inventory.json",accepted_import_receipt_sha256:"accepted_imports.json",
  checkout_payload_index_sha256:"checkout_payload_index.json",checkout_transport_contract_sha256:"checkout_transport_contract.json",
  official_wrapper_sha256:"official/run_same_object.py",official_helper_sha256:"official/replay_owned_module.py",
  stdout_producer_sha256:"print_retained_diagnostics.py",owned_decoder_source_sha256:"owned_decoder/decode_owned_original.js",
  owned_decoder_contract_sha256:"owned_decoder/binding_contract.json",
  expected_official_protection_shape_sha256:"expected_official_protection_shape.json",
  accepted_native_cnf_verification_sha256:"reference/native_cnf_verification.json",
  accepted_import_source_inventory_sha256:"reference/accepted_source_inventory.json",
  dependency_binding_sha256:"dependency_binding.json",acceptance_contracts_sha256:"acceptance_contracts.json",
  stdout_export_contract_sha256:"stdout_export_contract.json",first_attempt_budget_sha256:"metadata/first_attempt_budget.json"
 };
 for(const [key,path]of Object.entries(bindings))plan[key]=f[path].sha256;
 plan.compile_source_files=old.compile_source_files.map(row=>{const p=f["compile_source/"+row.path];return {path:row.path,bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob};});
 plan.owned_stdout_decoder={...f["owned_decoder/decode_owned_original.js"],function_name:c.decoder_function};
 delete plan.owned_stdout_decoder.mode;
 plan.stdout_diagnostic={...old.stdout_diagnostic,schema:c.protocol,sha256:f["print_retained_diagnostics.py"].sha256};
 plan.bootstrap_helpers.downloader={...plan.bootstrap_helpers.downloader,...f["download_bootstrap_artifacts.py"]};
 plan.bootstrap_helpers.runtime_restorer={...plan.bootstrap_helpers.runtime_restorer,...f["restore_runtime_portable.py"]};
 plan.required_helper_aliases=[f["helpers/download_bootstrap_artifacts.py"],f["helpers/restore_runtime_portable.py"]];
 s.plan=plan;s.plan_digest_paths=bindings;
 const raw=JSON.stringify(plan,null,2)+"\n";s.raw["plan.json"]=raw;s.files["plan.json"]={path:"plan.json",mode:"100644",...H.pinText(raw)};
 return s;
}
return {buildNN22NilPlan};
