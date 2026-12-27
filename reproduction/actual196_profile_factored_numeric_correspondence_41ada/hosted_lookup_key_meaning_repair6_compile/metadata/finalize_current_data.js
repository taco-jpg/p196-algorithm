return function finalizeData(U,load,store){
 const {C,raw,old,put,desc,history,pin,inherited}=U,src=pin(raw("source")),api=pin(raw("api")),ra=pin(raw("rootAPI")),failed=load("R6:currentFailure"),n=load("R6:checkoutComputed");
 const ix=U.data("checkout_payload_index.json");
 put("history/construction_corrections/0002_index_draft.json",ix);
 Object.assign(ix,{origin_requirements:pin(U.get("requirements.json")),git_tree:n.tree,entry_count:n.count,total_payload_bytes:n.total,maximum_payload_bytes:n.max,
 donor_requirements:pin(old("requirements.json")),donor_checkout_tree:JSON.parse(old("checkout_payload_index.json")).git_tree,donor_entries_preserved:1372});
 for(const k of ["count","total_bytes","checkout_tree","source_requirements_sha256","source_requirements_git_blob"])delete ix[k];
 put("checkout_payload_index.json",ix);
 const inv=U.data("compile_source/harness/import_inventory.json");
 Object.assign(inv,{resource_repair_source_commit:C.source,source_API_review_sha256:api.sha256,
 source_dependency_inventory_sha256:pin(old("compile_source/harness/import_inventory.json")).sha256});
 put("compile_source/harness/import_inventory.json",inv);
 const inputs=U.data("compile_source/harness/execution_inputs.json");
 inputs.import_inventory_sha256=desc("compile_source/harness/import_inventory.json").sha256;put("compile_source/harness/execution_inputs.json",inputs);
 const ep=JSON.parse(old("compile_source/harness/endpoint_plan.json"));history("compile_source/harness/endpoint_plan.json");
 Object.assign(ep,{source_sha256:src.sha256,source_bytes:src.bytes,actual_source_review:{commit:C.api,...api},root_source_adoption:{commit:C.rootAPI,...ra},
 repair_index:6,lookup_key_meaning_repair_index:6,previous_source_sha256:pin(raw("previous_source")).sha256,
 latest_original_failure_commit:C.failure,current_previous_failure:failed,inherited_metadata_scope:inherited("compile_source/harness/endpoint_plan.json"),
 source_endpoint_inventory_source:desc("selector_repair6_evidence/source/review_request.json")});
 delete ep.source_endpoint_plan_sha256;put("compile_source/harness/endpoint_plan.json",ep);
 const progress=JSON.parse(old("structural_repair5_evidence/declaration_progress_contract.json"));
 Object.assign(progress,{source:src,source_commit:C.source,repair_index:6,current_source_API:C.rootAPI,
 current_source_resource_contract_sha256:desc("elaboration_repair_evidence/resource_limits.json").sha256,
 inherited_metadata_scope:{origin_commit:C.donor,exact_record:"structural_repair5_evidence/declaration_progress_contract.json",previous_failed_source_is_historical:true},
 current_previous_failure:failed});
 put("selector_repair6_evidence/declaration_progress_contract.json",progress);
 for(const p of ["dependency_binding.json","acceptance_contracts.json"]){
  const d=JSON.parse(old(p));history(p);
  Object.assign(d,{source_sha256:src.sha256,repair_index:6,lookup_key_meaning_repair_index:6,latest_original_failure_commit:C.failure,
 current_previous_failure:failed,inherited_metadata_scope:inherited(p)});
  if(p==="dependency_binding.json")d.resource_repair_source_commit=C.source;
  else Object.assign(d,{source_bytes:src.bytes,source_boundary_commit:C.source,source_API_review:{commit:C.api,...api},root_source_adoption:{commit:C.rootAPI,...ra}});
  put(p,d);
 }
 return {index:desc("checkout_payload_index.json"),inputs:desc("compile_source/harness/execution_inputs.json"),inventory:desc("compile_source/harness/import_inventory.json")};
};