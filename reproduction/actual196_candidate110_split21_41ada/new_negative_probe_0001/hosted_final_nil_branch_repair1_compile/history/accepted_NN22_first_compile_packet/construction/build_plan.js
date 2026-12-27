return function constructNewNegativePlan(s,c,sevenPlan,c21Plan,c21Files,H) {
"use strict";const J=x=>JSON.stringify(x,null,2)+"\n",pin=H.pinText;
function put(path,raw){s.raw[path]=raw;s.files[path]={path,mode:"100644",...pin(raw)};}
for(const path of ["download_bootstrap_artifacts.py","restore_runtime_portable.py"]){if(!c21Files[path])throw new Error("bootstrap alias "+path);s.files[path]={...c21Files[path],path};}
function names(value){
 if(typeof value==="string")return value.split("reproduction/actual196_candidate110_split21_41ada/hosted_concrete21_first_compile").join(c.new_prefix)
 .split("Agent104.DFASafety.NativeRefinements.Candidate110Concrete21Checkpoint").join(c.target.namespace)
 .split("Candidate110Concrete21Checkpoint").join(c.target.short_name)
 .split("candidate110_concrete21_checkpoint").join("candidate110_new_negative22")
 .split("candidate110-concrete21-checkpoint").join("candidate110-new-negative22")
 .split("candidate110-concrete21").join("candidate110-new-negative22")
 .split("CANDIDATE110_CONCRETE21_CHECKPOINT").join("CANDIDATE110_NEW_NEGATIVE_CONSTRAINTS");
 if(Array.isArray(value))return value.map(names);
 if(value&&typeof value==="object")return Object.fromEntries(Object.entries(value).map(([k,v])=>[k,names(v)]));
 return value;
}
const p=names(c21Plan),counts=s.counts;
Object.assign(p,{status:"BOUND_13_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION",
 package:c.new_prefix,branch:c.branch,workflow_path:c.workflow_path,module:c.target.module,
 module_count:1,endpoint_count:3,endpoints:c.target.endpoints,source_sha256:c.target.source.sha256,source_git_blob:c.target.source.git_blob,source_bytes:c.target.source.bytes,
 compile_preparation_commit:c.target.source_commit,parent_source_prefix:c.target.source_prefix,parent_source_files:5,
 accepted_dependencies:13,required_dependencies:13,pending_full_dependencies:0,target_closure:14,physical_import_paths:26,
 protected_paths:counts.protected_paths,distinct_payloads:counts.distinct_payloads,
 prospective_compile_protection_entries:counts.compile_protections,prospective_official_protection_entries:counts.official_protections,
 checkout_payload_count:counts.checkout_count,checkout_payload_bytes:counts.checkout_bytes,checkout_maximum_payload_bytes:counts.checkout_maximum,checkout_payload_tree:counts.checkout_tree,
 source_api_review_commit:c.independent_source_API.commit,source_api_review_sha256:c.independent_source_API.record.sha256,source_preparation_review_sha256:c.independent_source_API.record.sha256,
 source_Root_API_adoption_sha256:c.current_Root_source_API.record.sha256,Root_source_API_commit:c.current_Root_source_API.commit,Root_source_api_review_sha256:c.current_Root_source_API.record.sha256,
 source_API_roles_alias_one_exact_Root_record:false,
 planned_fresh_endpoint_count:3,first_timeout_seconds:600,official_timeout_per_step:180,scheduled_proof_stage_budget_seconds:960,
 per_attempt_maximum_seconds:1200,compile_child_outer_timeout_seconds:660,official_child_outer_timeout_seconds:420,
 compiler_command:["python3","-B",c.runtime_relative+"/harness/compile_new_module.py",c.target.module,"--group",c.target.short_name,"--seconds","600","--stack-kib","262144"],
 runtime:sevenPlan.runtime,target_axiom_print_commands:3,
 fresh_imported_audit_query:"import "+c.target.module+"\n"+c.target.endpoints.map(e=>"#print axioms "+e+"\n").join(""),
 donor_operations:{minimal_closure:c.donor,combined_pipeline:c.combined_donor,accepted_checks_replayed:0},
 mathematical_pending_imports:[],accepted_source_object_pairs_unchanged:true,
 old_target_attempts:0,source_proof_status:"UNCOMPILED"});
for(const key of ["accepted_donor_FULL_sha256","accepted_donor_inventory_sha256","accepted_donor_requirements_sha256","dependency_projection_sha256"])delete p[key];
const pinFields={
 parent_source_inventory_sha256:"history/parent_source_inventory.json",
 restorer_sha256:"restore_inputs.py",installer_sha256:"install_new_source.py",requirements_sha256:"requirements.json",
 harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",
 workflow_sha256:"workflow.yml.draft",dependency_guard_sha256:"require_actual_dependencies.py",
 compile_contract_sha256:"compile_source/first_compile_contract.json",endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",
 inventory_sha256:"compile_source/harness/import_inventory.json",accepted_import_receipt_sha256:"accepted_imports.json",
 checkout_payload_index_sha256:"checkout_payload_index.json",checkout_transport_contract_sha256:"checkout_transport_contract.json",
 accepted_native_cnf_verification_sha256:"reference/native_cnf_verification.json",accepted_import_source_inventory_sha256:"reference/accepted_source_inventory.json",
 dependency_binding_sha256:"dependency_binding.json",acceptance_contracts_sha256:"acceptance_contracts.json",
 official_wrapper_sha256:"official/run_same_object.py",official_helper_sha256:"official/replay_owned_module.py",
 stdout_producer_sha256:"print_retained_diagnostics.py",owned_decoder_source_sha256:"owned_decoder/decode_owned_original.js",
 owned_decoder_contract_sha256:"owned_decoder/binding_contract.json",expected_official_protection_shape_sha256:"expected_official_protection_shape.json",
 stdout_export_contract_sha256:"stdout_export_contract.json",first_attempt_budget_sha256:"metadata/first_attempt_budget.json"};
for(const [key,path]of Object.entries(pinFields)){if(!s.files[path])throw new Error("plan pin path "+path);p[key]=s.files[path].sha256;}
p.compile_source_files=["first_compile_contract.json","harness/compile_new_module.py","harness/endpoint_plan.json","harness/execution_inputs.json","harness/import_inventory.json","independent_source_API_review.json",c.target.short_name+".lean.txt"].map(path=>{const f=s.files["compile_source/"+path];return {path,bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob};});
p.owned_stdout_decoder={path:"owned_decoder/decode_owned_original.js",bytes:s.files["owned_decoder/decode_owned_original.js"].bytes,sha256:s.files["owned_decoder/decode_owned_original.js"].sha256,git_blob:s.files["owned_decoder/decode_owned_original.js"].git_blob,function_name:s.decoder_contract.function_name};
p.stdout_diagnostic={schema:s.decoder_contract.protocol,source:"print_retained_diagnostics.py",sha256:s.files["print_retained_diagnostics.py"].sha256,maximum_file_bytes:4194304,maximum_total_bytes:16777216,maximum_original_log_utf8_bytes:67108864,chunk_bytes:3072,fixed_paths:37,existing_files_only:true,no_network:true,no_git_writes:true,no_proof_calls:true};
put("plan.json",J(p));s.plan=p;s.plan_pin_fields=pinFields;
return s;};