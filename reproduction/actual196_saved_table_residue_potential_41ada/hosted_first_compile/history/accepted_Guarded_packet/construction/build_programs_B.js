return function buildGuardedProgramsB(s,I,H) {
"use strict";const c=I.config,D=I.donor,pin=H.pinText;
function put(p,r){s.raw[p]=r;s.files[p]={path:p,mode:"100644",...pin(r)};}
function work(path,fn){
 const old=D[path];if(typeof old!=="string")throw Error("Missing program "+path);
 if(s.program_derivations.some(x=>x.path===path))throw Error("Program already constructed "+path);
 let text=old;const operations=[];
 function swap(before,after,label,count){
  if(before===after)return;
  const offsets=[];let at=0;while((at=text.indexOf(before,at))>=0){offsets.push(at);at+=before.length;}
  if(count!==undefined&&offsets.length!==count)throw Error(path+" "+label+": expected "+count+", got "+offsets.length);
  if(!offsets.length)throw Error(path+" missing "+label);
  text=text.split(before).join(after);operations.push({label,before,after,count:offsets.length,before_offsets:offsets});
 }
 function maybe(a,b,label){if(text.includes(a))swap(a,b,label);}
 function rename(){
  maybe(c.template.prefix,c.new_prefix,"current package");
  maybe("reproduction/actual196_candidate110_split21_41ada/new_negative_probe_0001/bool_projection_repair_0001/source_preparation",c.target.source_prefix,"current source prefix");
  maybe("Agent104.DFASafety.NativeRefinements.NewNegativeConstraints0001",c.target.namespace,"qualified theorem namespace");
  maybe("NativeRefinements.NewNegativeConstraints0001","NativeRefinements.GuardedHornSeparation0001","theorem namespace suffix");
  maybe("Candidate110NewNegativeConstraints",c.target.short_name,"logical module basename");
  maybe("candidate110_new_negative22","guarded_horn_separation_0001","runtime and staging");
  maybe("candidate110-new-negative22","guarded-horn-separation-0001","protocol and workflow");
  maybe("CANDIDATE110_NEW_NEGATIVE_CONSTRAINTS_BOOL_PROJECTION_REPAIR_SOURCE_API","GUARDED_HORN_SEPARATION_0001_SOURCE_API","current source API status");
  maybe("CANDIDATE110_NEW_NEGATIVE_CONSTRAINTS","GUARDED_HORN_SEPARATION_0001","current operation statuses");
 }
 fn({swap,maybe,rename});
 let inverse=text;for(const o of [...operations].reverse())for(let k=o.before_offsets.length-1;k>=0;k--){const p=o.before_offsets[k]+k*(o.after.length-o.before.length);if(inverse.slice(p,p+o.after.length)!==o.after)throw Error("Inverse position "+path);inverse=inverse.slice(0,p)+o.before+inverse.slice(p+o.after.length);}
 if(inverse!==old)throw Error("Inverse body "+path);
 put(path,text);s.program_derivations.push({path,template_commit:c.template.commit,template_status:"INDEPENDENT_SOURCE_REVIEW_PUBLISHED",before:pin(old),after:pin(text),operations,operation_count:operations.length,substitution_count:operations.reduce((n,o)=>n+o.count,0),forward_exact:true,inverse_exact:true,source_evaluations:0});
}

const J=x=>JSON.stringify(x,null,2)+"\n",oldfile=p=>pin(D[p]);
const desc=p=>({path:p,bytes:s.files[p].bytes,sha256:s.files[p].sha256,git_blob:s.files[p].git_blob});
function names(v){
 if(typeof v==="string")return v.split(c.template.prefix).join(c.new_prefix)
 .split("reproduction/actual196_candidate110_split21_41ada/new_negative_probe_0001/bool_projection_repair_0001/source_preparation").join(c.target.source_prefix)
 .split("Agent104.DFASafety.NativeRefinements.NewNegativeConstraints0001").join(c.target.namespace)
 .split("Candidate110NewNegativeConstraints").join(c.target.short_name)
 .split("candidate110_new_negative22").join("guarded_horn_separation_0001")
 .split("candidate110-new-negative22").join("guarded-horn-separation-0001")
 .split("new-negative22").join("guarded-horn-separation-0001")
 .split("CANDIDATE110_NEW_NEGATIVE_CONSTRAINTS_BOOL_PROJECTION_REPAIR_SOURCE_API").join("GUARDED_HORN_SEPARATION_0001_SOURCE_API")
 .split("CANDIDATE110_NEW_NEGATIVE_CONSTRAINTS").join("GUARDED_HORN_SEPARATION_0001")
 .split("three-endpoint").join("two-endpoint");
 if(Array.isArray(v))return v.map(names);
 return v&&typeof v==="object"?Object.fromEntries(Object.entries(v).map(([k,x])=>[k,names(x)])):v;
}
const contract=names(JSON.parse(D["compile_source/first_compile_contract.json"]));
Object.assign(contract,{source_boundary_commit:c.target.source_commit,module:c.target.module,source_sha256:c.target.source.sha256,source_bytes:c.target.source.bytes,source_review_sha256:c.independent_source_API.record.sha256,source_review_status:"PASS_GUARDED_HORN_SEPARATION_0001_SOURCE_API",harness_sha256:s.files["compile_source/harness/compile_new_module.py"].sha256,execution_inputs_sha256:s.files["compile_source/harness/execution_inputs.json"].sha256,inventory_sha256:s.files["compile_source/harness/import_inventory.json"].sha256,endpoint_plan_sha256:s.files["compile_source/harness/endpoint_plan.json"].sha256,requirements_sha256:s.files["requirements.json"].sha256,endpoint_count:2,endpoints:c.target.endpoints,compiler_timeout_seconds:60,official_timeout_per_step:60,Root_source_API_commit:c.current_Root_source_API.commit,Root_source_API_review_sha256:c.current_Root_source_API.record.sha256,planned_fresh_endpoint_count:2,scheduled_proof_stage_budget_seconds:180,target_axiom_print_commands:2});
put("compile_source/first_compile_contract.json",J(contract));s.compile_contract=contract;
work("install_new_source.py",({swap,rename})=>{
 rename();swap(oldfile("compile_source/first_compile_contract.json").sha256,s.files["compile_source/first_compile_contract.json"].sha256,"current compiled-source contract pin",1);
 swap("2b0687e805a30b720c4c950b598e9687c09aebb2",c.target.source_commit,"current source commit",1);
 swap(JSON.parse(D["plan.json"]).source_sha256,c.target.source.sha256,"current mathematical source pin",1);
});
const dc=names(JSON.parse(D["owned_decoder/binding_contract.json"]));
dc.decoder=desc("owned_decoder/decode_owned_original.js");dc.producer=desc("print_retained_diagnostics.py");
Object.assign(dc.scope,{module:c.target.module,source:c.target.source,endpoint_count:2,endpoints:c.target.endpoints});
dc.reviewed_immediate_template={commit:c.template.commit,decoder:oldfile("owned_decoder/decode_owned_original.js"),independent_source_review_commit:c.template.independent_operations_review_commit,independent_decoder_review:desc("reference/reviewed_NN22_decoder_peer.json"),independent_operations_review:desc("reference/reviewed_NN22_operations_peer.json"),readback_commit:c.template.review_readback_commit,old_comparisons_replayed:0};
put("owned_decoder/binding_contract.json",J(dc));s.decoder_contract=dc;
const intake=names(JSON.parse(D["original_intake_contract.json"]));Object.assign(intake,{decoder:dc.decoder,producer:dc.producer,module:c.target.module,source:c.target.source,endpoint_count:2,endpoints:c.target.endpoints});put("original_intake_contract.json",J(intake));s.intake_contract=intake;
const stdout=names(JSON.parse(D["stdout_export_contract.json"]));Object.assign(stdout,{producer:dc.producer,source:{module:c.target.module,...c.target.source},endpoint_count:2,endpoints:c.target.endpoints});stdout.source_stages.endpoint_count=2;put("stdout_export_contract.json",J(stdout));s.stdout_contract=stdout;
const role=names(JSON.parse(D["owned_decoder/role_projection.json"]));role.producer=s.files["print_retained_diagnostics.py"];role.decoder=s.files["owned_decoder/decode_owned_original.js"];put("owned_decoder/role_projection.json",J(role));s.role_projection=role;
const shape=names(JSON.parse(D["expected_official_protection_shape.json"]));shape.original_fixed_paths=s.fixture.protected_files;shape.original_fixed_count=35;shape.newly_bound_count=23;shape.expected_complete_count=58;put("expected_official_protection_shape.json",J(shape));s.official_shape=shape;
const scope={schema:"p196.guarded_horn.scope_and_acceptance.v1",module:c.target.module,namespace:c.target.namespace,source:c.target.source,source_commit:c.target.source_commit,source_API:c.independent_source_API,Root_source_API:c.current_Root_source_API,accepted_imports:13,total_closure:14,physical_import_paths:26,restored_paths:35,payload_locators:35,compile_protections:36,official_protections:58,endpoints:c.target.endpoints,endpoint_count:2,planned_new_target_compiles:1,planned_same_object_kernel_replays:1,planned_fresh_imported_axiom_audits:1,planned_fresh_endpoint_count:2,compiler_timeout_seconds:60,official_timeout_per_step:60,scheduled_proof_stage_budget_seconds:180,address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,warning_as_error:true,source_only:true,execution_authorized:false,activation_owner:"Root",target_compiled:false,full_kernel_acceptance:false,actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_object:null,actual_compile_receipt:null,actual_kernel_receipt:null,actual_axiom_receipt:null,mathematical_scope:"The unchanged source proves a necessary conditional quotient-separation disjunction for the same supplied all-width Closed and Safe DFA and original seed acceptance. Input acceptance is an explicit premise of the first endpoint. The second endpoint preserves the disjunction, rather than asserting unconditional successor separation. No concrete safe closed seed-accepting witness, authenticated native capture, whole encoder correspondence or P196 result is claimed.",source_unchanged:true,no_prior_target_execution:true,old_import_compiles:0,old_proof_replays:0,original_requests:0,decoder_invocations:0,P196:"UNRESOLVED"};
put("scope_and_acceptance_contract.json",J(scope));s.scope=scope;
const p=names(JSON.parse(D["plan.json"])),n=s.counts;
Object.assign(p,{package:c.new_prefix,branch:c.branch,workflow_path:c.workflow_path,module:c.target.module,module_count:1,endpoint_count:2,endpoints:c.target.endpoints,source_sha256:c.target.source.sha256,source_git_blob:c.target.source.git_blob,source_bytes:c.target.source.bytes,compile_preparation_commit:c.target.source_commit,parent_source_prefix:c.target.source_prefix,parent_source_files:4,checkout_payload_count:n.checkout_count,checkout_payload_bytes:n.checkout_bytes,checkout_maximum_payload_bytes:n.checkout_maximum,checkout_payload_tree:n.checkout_tree,source_api_review_commit:c.independent_source_API.commit,source_api_review_sha256:c.independent_source_API.record.sha256,source_preparation_review_sha256:c.independent_source_API.record.sha256,source_Root_API_adoption_sha256:c.current_Root_source_API.record.sha256,Root_source_API_commit:c.current_Root_source_API.commit,Root_source_api_review_sha256:c.current_Root_source_API.record.sha256,planned_fresh_endpoint_count:2,first_timeout_seconds:60,official_timeout_per_step:60,scheduled_proof_stage_budget_seconds:180,compile_child_outer_timeout_seconds:180,official_child_outer_timeout_seconds:180,compiler_command:["python3","-B",c.runtime_relative+"/harness/compile_new_module.py",c.target.module,"--group",c.target.short_name,"--seconds","60","--stack-kib","262144"],target_axiom_print_commands:2,fresh_imported_audit_query:"import "+c.target.module+"\n"+c.target.endpoints.map(e=>"#print axioms "+e+"\n").join(""),reviewed_immediate_template:c.template});
const fieldMap={parent_source_inventory_sha256:"history/parent_source_inventory.json",restorer_sha256:"restore_inputs.py",installer_sha256:"install_new_source.py",requirements_sha256:"requirements.json",harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",workflow_sha256:"workflow.yml.draft",dependency_guard_sha256:"require_actual_dependencies.py",compile_contract_sha256:"compile_source/first_compile_contract.json",endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",inventory_sha256:"compile_source/harness/import_inventory.json",accepted_import_receipt_sha256:"accepted_imports.json",checkout_payload_index_sha256:"checkout_payload_index.json",checkout_transport_contract_sha256:"checkout_transport_contract.json",accepted_native_cnf_verification_sha256:"reference/native_cnf_verification.json",accepted_import_source_inventory_sha256:"reference/accepted_source_inventory.json",dependency_binding_sha256:"dependency_binding.json",acceptance_contracts_sha256:"acceptance_contracts.json",official_wrapper_sha256:"official/run_same_object.py",official_helper_sha256:"official/replay_owned_module.py",stdout_producer_sha256:"print_retained_diagnostics.py",owned_decoder_source_sha256:"owned_decoder/decode_owned_original.js",owned_decoder_contract_sha256:"owned_decoder/binding_contract.json",expected_official_protection_shape_sha256:"expected_official_protection_shape.json",stdout_export_contract_sha256:"stdout_export_contract.json",first_attempt_budget_sha256:"metadata/first_attempt_budget.json"};
for(const[k,path]of Object.entries(fieldMap))p[k]=s.files[path].sha256;
p.compile_source_files=["first_compile_contract.json","harness/compile_new_module.py","harness/endpoint_plan.json","harness/execution_inputs.json","harness/import_inventory.json","independent_source_API_review.json",c.target.short_name+".lean.txt"].map(path=>({path,bytes:s.files["compile_source/"+path].bytes,sha256:s.files["compile_source/"+path].sha256,git_blob:s.files["compile_source/"+path].git_blob}));
p.owned_stdout_decoder={...dc.decoder,function_name:dc.function_name};
p.stdout_diagnostic={...p.stdout_diagnostic,schema:dc.protocol,sha256:dc.producer.sha256};
put("plan.json",J(p));s.plan=p;s.plan_pin_fields=fieldMap;
return s;
}