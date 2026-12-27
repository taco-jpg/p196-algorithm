"use strict";
function bindEightRuntime(input,H) {
 const J=x=>JSON.stringify(x,null,2)+"\n",out={},checks=[];
 const check=(id,p)=>checks.push({id,pass:!!p});
 const meta=input.actual_core,parent=input.actual_parent;
 const contract=JSON.parse(input.core_contract),ready=JSON.parse(input.core_readiness),scope=JSON.parse(input.core_scope);
 check("actual-core",meta.sha==="2c70f5ea86ed28953f46d38aba8fc8cd14861585");
 check("actual-tree",meta.tree.sha==="7fbbd3a964590cad03a2b7307b27ca785a367d44");
 check("actual-sole-parent",meta.parents.length===1&&meta.parents[0].sha===parent.sha&&parent.sha==="cea7e7b88922dbf1aea476added0350fbf4d4015");
 check("whole-core-readbacks122",input.core_file_records.length===122&&new Set(input.core_file_records.map(x=>x.name)).size===122);
 check("exact-core-delta195",input.actual_core_delta.length===195&&input.actual_core_delta.filter(x=>x.status==="added").length===194&&input.actual_core_delta.filter(x=>x.status==="modified").length===1);
 check("delta-only-subject-prefix",input.actual_core_delta.every(x=>x.path.startsWith(input.prefix+"/")));
 check("only-readiness-modified",input.actual_core_delta.filter(x=>x.status==="modified").every(x=>x.path===input.prefix+"/READINESS.json"));
 check("core-unbound-contract",contract.reviewed_commit===null&&contract.source_identity_binding_pending===true);
 check("core-unbound-readiness",ready.source_commit===null&&ready.source_identity_binding_pending===true);
 check("actual-core-counts",contract.new_module_count===8&&contract.new_endpoint_count===8&&contract.new_native_stages===24&&contract.old_module_count===93);
 check("unchanged-scope-inactive",scope.status==="PREPARED_INACTIVE"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
 check("returned-author624",input.returned_reproduction.status==="PASS"&&input.returned_reproduction.checks_passed===624&&input.returned_reproduction.checks_failed===0&&input.returned_reproduction.boundary_models===38&&input.returned_reproduction.generated_files===68);
 check("operations-zero",Object.values(input.operations).every(x=>x===0));
 const by=Object.fromEntries(input.core_file_records.map(x=>[x.name,x]));
 for(const[role,pin]of Object.entries(contract.roles)){
  const n=pin.path.slice(input.prefix.length+1),r=by[n];
  check("actual-role:"+role,!!r&&r.commit===meta.sha&&r.bytes===pin.bytes&&r.sha256===pin.sha256&&r.git_blob===pin.git_blob&&r.current_leaf.sha===pin.git_blob&&r.current_leaf.size===pin.bytes);
 }
 check("24-current-roles",Object.keys(contract.roles).length===24);
 contract.reviewed_commit=meta.sha;contract.source_identity_binding_pending=false;
 ready.source_commit=meta.sha;ready.source_identity_binding_pending=false;
 out["CONTROL_REVIEW_CONTRACT.json"]=J(contract);
 out["READINESS.json"]=J(ready);
 const modifications=[
  {path:"CONTROL_REVIEW_CONTRACT.json",before:input.core_contract,after:out["CONTROL_REVIEW_CONTRACT.json"]},
  {path:"READINESS.json",before:input.core_readiness,after:out["READINESS.json"]}
 ];
 out["runtime_integration/CORE_READBACK_RECEIPT.json"]=J({
  schema:"p196-eight-runtime-core-readback-v1",status:"ACTUAL_SOURCE_CORE_FULLY_READ",
  actual_core:meta,actual_parent:parent,actual_subtree:input.actual_core_subtree,
  actual_delta:input.actual_core_delta,complete_file_count:input.core_file_records.length,
  complete_files:input.core_file_records,whole_returned_reproduction:input.returned_reproduction,
  source_audit_changes:0,opaque_payloads_read:0,saved_log_bodies_read:0,original_endpoint_requests:0,ref_mutations:0,
  qualification:"All current runtime text bodies are complete and bound to the actual source tree. Existing binary/log grafts remain metadata-only; no native approval is inferred."
 });
 out["runtime_integration/RUNTIME_CORE_BINDING.json"]=J({
  schema:"p196-eight-runtime-actual-core-binding-v1",status:"ACTUAL_SOURCE_BOUND_CURRENT_CONTROLS_PENDING",
  actual_core:meta,source_preparation_parent:parent.sha,reviewed_commit:meta.sha,
  bound_contract:H(out["CONTROL_REVIEW_CONTRACT.json"]),bound_readiness:H(out["READINESS.json"]),
  controller:contract.roles.controller,workflow:contract.roles.workflow,roles:contract.roles,
  fixed_counts:{modules:8,endpoints:8,stages:24,providers:93,base_providers:91,extra_providers:2,grafts:111},
  runtime_body_changes:0,source_audit_changes:0,
  future_nine_outcome:null,retirement_commit:null,activation_base:null,root_control:null,independent_control:null,
  qualification:"This binds the actual immutable executable core only. Root must choose the later actual receiving base and supply both fresh controls before activation."
 });
 out["runtime_integration/BINDING_DELTA.json"]=J({
  schema:"p196-eight-runtime-binding-delta-v1",parent:meta.sha,
  modifications,added_paths:["runtime_integration/CORE_READBACK_RECEIPT.json","runtime_integration/RUNTIME_CORE_BINDING.json",
   "runtime_integration/BINDING_DELTA.json","runtime_integration/BINDING_CHECKS.json",
   "runtime_integration/BINDING_INPUTS.json","runtime_integration/bind_core.js","runtime_integration/reproduce_binding.mjs"],
  exact_modified_fields:{"CONTROL_REVIEW_CONTRACT.json":["reviewed_commit","source_identity_binding_pending"],
   "READINESS.json":["source_commit","source_identity_binding_pending"]},
  runtime_changes:0,source_audit_changes:0,scope_changes:0,activation_changes:0
 });
 out["runtime_integration/BINDING_CHECKS.json"]=J({
  schema:"p196-eight-runtime-binding-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FAILED",
  checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,
  author_reproduction:input.returned_reproduction,python_executions:0,lean_executions:0,ref_mutations:0
 });
 if(checks.some(x=>!x.pass))throw Error(JSON.stringify(checks.filter(x=>!x.pass)));
 return out;
}
