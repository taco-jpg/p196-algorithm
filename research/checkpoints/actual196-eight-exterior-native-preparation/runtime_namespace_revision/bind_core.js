"use strict";
function bindCurrentEight(input,H) {
 const out={},checks=[],J=x=>JSON.stringify(x,null,2)+"\n";
 const check=(id,pass)=>checks.push({id,pass:!!pass});
 const core=input.actual_core,receiving=input.actual_receiving_parent,retirement=input.actual_retirement;
 const contract=JSON.parse(input.core_contract),ready=JSON.parse(input.core_readiness),scope=JSON.parse(input.core_scope),manifest=JSON.parse(input.core_manifest);
 const prefix=input.prefix;
 check("actual-corrected-core",core.sha==="6a75c278f5e925a08b96111c39a5306c848df290"&&core.tree.sha==="70d305fc6d75619b79ebae861a5345ecf6df3b03");
 check("sole-receiving-parent",core.parents.length===1&&core.parents[0].sha===receiving.sha&&receiving.sha==="be9312192aa22d8d585fcb2799b84fcbc2405632");
 check("sole-actual-retirement-parent",receiving.parents.length===1&&receiving.parents[0].sha===retirement.sha&&retirement.sha==="5a2b96755fdc58cdb1c65b619d804e2217eb6b10");
 check("actual-prefix-path",input.actual_core_prefix_path.chain[0].tree===core.tree.sha&&input.actual_core_prefix_path.entry.sha==="7d0bbb1ac3b1a69ebdf56263d22daf59a685ce01");
 check("exact25-current-changes",input.actual_core_delta.length===25&&input.actual_core_delta.filter(x=>x.status==="modified").length===7&&input.actual_core_delta.filter(x=>x.status==="added").length===18);
 check("no-outside-or-removal",input.actual_core_delta.every(x=>x.path.startsWith(prefix+"/")&&["modified","added"].includes(x.status)));
 check("unbound-core-contract",contract.reviewed_commit===null&&contract.source_identity_binding_pending===true);
 check("unbound-core-readiness",ready.source_commit===null&&ready.source_identity_binding_pending===true);
 check("inactive-scope",scope.status==="PREPARED_INACTIVE"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
 check("fixed8-full8-provider93-stages24",contract.new_module_count===8&&contract.new_endpoint_count===8&&contract.old_module_count===93&&contract.new_native_stages===24);
 check("unchanged-old6-grafts111",contract.legacy_module_count===6&&contract.legacy_graft_count===111);
 check("target-descriptor",contract.target_descriptor_sha256==="45ea50f90f3f4dd0222b188bab65433041c15db5a7408379065afc3a2670c37e");
 check("current24-roles",Object.keys(contract.roles).length===24);
 const readMap=new Map(input.core_readbacks.map(x=>[x.path,x]));
 check("155-complete-current-texts",readMap.size===155&&input.core_readbacks.length===155);
 check("core-manifest154-plus-itself",manifest.text_files.length===154&&readMap.has(prefix+"/RUNTIME_CORE_FILE_MANIFEST.json"));
 for(const [name,role] of Object.entries(contract.roles)) {
  const r=readMap.get(role.path);
  check("role-"+name,!!r&&r.bytes===role.bytes&&r.sha256===role.sha256&&r.git_blob===role.git_blob);
 }
 for(const r of input.core_readbacks) {
  const leaf=r.relative_leaf;
  check("current-leaf-"+r.path,leaf.type==="blob"&&leaf.mode==="100644"&&leaf.sha===r.git_blob&&leaf.size===r.bytes&&r.current_root_tree===core.tree.sha&&r.current_subtree===input.actual_core_prefix_path.entry.sha);
 }
 for(const p of manifest.text_files) {
  const r=readMap.get(p.path);
  if(!r||r.bytes!==p.bytes||r.sha256!==p.sha256||r.git_blob!==p.git_blob)throw Error("manifest pin "+p.path);
 }
 check("complete-manifest-pins",true);
 check("qualified-print-controller",contract.roles.controller.bytes===69773&&contract.roles.controller.git_blob==="0d40293e33a7fdd76ffd3a563c64590090d1c609"&&contract.roles.controller.sha256==="e8d84eb1e9010dfdd5bc66cf373bfba31358d82933b4f1da45e6c171e0e05c0a");
 check("actual-partial-result",contract.actual_retirement_base===retirement.sha&&ready.retirement_commit===retirement.sha&&contract.actual_preceding_nine_result.partition.accepted.length===3);
 check("no-full-nine-acceptance-claim",contract.future_accepted_nine_result===null&&ready.accepted_nine_result===null);
 check("controls-and-activation-pending",contract.current_approval===false&&ready.current_root_control===null&&ready.current_independent_control===null&&ready.activation_base===null);
 check("current-returned103",input.returned_reproduction.status==="PASS"&&input.returned_reproduction.current_checks===103&&input.returned_reproduction.current_failed===0&&input.returned_reproduction.namespace_models===16);
 check("historical624-and38-separated",input.returned_reproduction.historical_reconstructed_runtime===624&&input.returned_reproduction.historical_reconstructed_binding===38);
 check("zero-native-original-payload-ref-actions",Object.values(input.operations).every(x=>x===0));
 contract.reviewed_commit=core.sha;contract.source_identity_binding_pending=false;
 ready.source_commit=core.sha;ready.source_identity_binding_pending=false;
 out["CONTROL_REVIEW_CONTRACT.json"]=J(contract);out["READINESS.json"]=J(ready);
 const restoreContract=JSON.parse(out["CONTROL_REVIEW_CONTRACT.json"]);restoreContract.reviewed_commit=null;restoreContract.source_identity_binding_pending=true;
 const restoreReady=JSON.parse(out["READINESS.json"]);restoreReady.source_commit=null;restoreReady.source_identity_binding_pending=true;
 check("exact-contract-two-field-inverse",J(restoreContract)===input.core_contract);
 check("exact-readiness-two-field-inverse",J(restoreReady)===input.core_readiness);
 const failed=checks.filter(x=>!x.pass);
 if(failed.length)throw Error("binding checks failed "+JSON.stringify(failed));
 out["runtime_namespace_revision/CORE_READBACK_RECEIPT.json"]=J({
  schema:"p196-eight-corrected-runtime-core-readback-v1",status:"ALL_CURRENT_TEXTS_EXACT",
  actual_core:core,actual_receiving_parent:receiving,actual_retirement:retirement,
  prefix_binding:input.actual_core_prefix_path,exact_delta:input.actual_core_delta,
  text_versions:input.core_readbacks.length,complete_text_records:input.core_readbacks,
  current_returned_reproduction:input.returned_reproduction,
  historical_counts_are_not_fresh_current_approval:true,
  source_audit_changes:0,operations:input.operations
 });
 out["runtime_namespace_revision/SOURCE_CORE_BINDING.json"]=J({
  schema:"p196-eight-corrected-runtime-core-binding-v1",status:"ACTUAL_RUNTIME_CORE_BOUND_NATIVE_PENDING",
  source_core:core.sha,source_tree:core.tree.sha,receiving_commit:receiving.sha,retirement_commit:retirement.sha,
  ordered_linear_chain:[retirement.sha,receiving.sha,core.sha],
  original_runtime_core:"2c70f5ea86ed28953f46d38aba8fc8cd14861585",
  original_runtime_binding:"b128483d0e97877096b5133c1d07ee1efca98ba3",
  historical_candidate_status:"BLOCKED_STATIC_QUALIFIED_PRINT_GUARD",
  source_preparation:"cea7e7b88922dbf1aea476added0350fbf4d4015",
  source_cache_snapshot:"7fac19008c12d71a4e44c85c90a2a4a8f1074b16",
  current_contract:H(out["CONTROL_REVIEW_CONTRACT.json"]),current_readiness:H(out["READINESS.json"]),
  exact_scope:H(input.core_scope),actual_preceding_result:contract.actual_preceding_nine_result,
  fixed:{modules:8,full_endpoints:8,native_stages:24,providers:93,base_providers:91,legacy_modules:6,legacy_grafts:111},
  current_controls:{root:null,independent:null},activation_base:null,
  source_audit_changes:0,production_extra2_intake:false,operations:input.operations
 });
 out["runtime_namespace_revision/BINDING_DELTA.json"]=J({
  schema:"p196-eight-corrected-runtime-binding-delta-v1",actual_source_core:core.sha,
  substitutions:[
   {path:"CONTROL_REVIEW_CONTRACT.json",fields:{reviewed_commit:{before:null,after:core.sha},source_identity_binding_pending:{before:true,after:false}},before:H(input.core_contract),after:H(out["CONTROL_REVIEW_CONTRACT.json"]),before_text:input.core_contract,after_text:out["CONTROL_REVIEW_CONTRACT.json"]},
   {path:"READINESS.json",fields:{source_commit:{before:null,after:core.sha},source_identity_binding_pending:{before:true,after:false}},before:H(input.core_readiness),after:H(out["READINESS.json"]),before_text:input.core_readiness,after_text:out["READINESS.json"]}
  ],runtime_changes:0,scope_changes:0,source_audit_changes:0,control_approvals_created:0
 });
 out["runtime_namespace_revision/BINDING_CHECKS.json"]=J({
  schema:"p196-eight-corrected-runtime-binding-checks-v1",status:"PASS",checks_passed:checks.length,checks_failed:0,
  checks,current_source_author_checks:103,current_source_namespace_models:16,
  historical_author_checks_reproduced:624,historical_binding_checks_reproduced:38,
  independent_current_control_approval:false,operations:input.operations
 });
 return out;
}