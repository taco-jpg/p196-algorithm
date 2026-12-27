function bindFivePropositionalReorder(core,files,receipt,H,U){
 const json=x=>JSON.stringify(x,null,2)+"\n",changed={},frames=[];
 const fields={"scope.json":["source_commit"],"CONTROL_REVIEW_CONTRACT.json":["reviewed_commit","source_snapshot"],"READINESS.json":["source_commit"],"PREPARATION_MANIFEST.json":["source_commit","reviewed_commit"]};
 for(const [name,keys]of Object.entries(fields)){
  const before=files[name],obj=JSON.parse(before);
  for(const key of keys){if(obj[key]!==null)throw Error("already bound "+name+"/"+key);obj[key]=core;}
  const after=json(obj);changed[name]=after;
  frames.push({path:name,before_pin:H(before),after_pin:H(after),complete_before:before,complete_after:after,changes:U.semanticChanges(JSON.parse(before),obj)});
 }
 const leaves=frames.flatMap(f=>f.changes.map(c=>({file:f.path,...c})));
 if(leaves.length!==6)throw Error("exact six identity leaves");
 changed["CORE_READBACK_RECEIPT.json"]=json(receipt);
 changed["FINAL_BINDING_DELTA.json"]=json({schema:"p196-five-propositional-reorder-final-binding-v1",required_reviewed_commit:core,source_snapshot:core,frames,changed_json_leaves:leaves,controller_source_audit_peer_workflow_unchanged:true,root_control_review:null,independent_control_review:null,activation_base:null,actual_core:receipt.actual_core,planned_core_parents:receipt.planned_core_parents,actual_parent_vector_matches_plan:receipt.actual_parent_vector_matches_plan,inherited_receipt_replacements:receipt.inherited_receipt_replacements,qualification:"Exactly four primary complete frames bind six null-to-core leaves. The complete core receipt and this delta are documentary replacements; the final publication receipt follows separately."});
 return {files:changed,frames,changed_json_leaves:leaves};
}
