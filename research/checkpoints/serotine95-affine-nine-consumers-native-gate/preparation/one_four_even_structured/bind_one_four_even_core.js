function bindOneFourEvenCore(core,files,receipt,H,U){
 if(!/^[0-9a-f]{40}$/.test(core))throw Error("Actual core required");
 const changed={},frames=[],json=x=>JSON.stringify(x,null,2)+"\n";
 const fields={"scope.json":["source_commit"],"CONTROL_REVIEW_CONTRACT.json":["reviewed_commit","source_snapshot"],"READINESS.json":["source_commit"],"PREPARATION_MANIFEST.json":["source_commit","reviewed_commit"]};
 for(const[name,keys]of Object.entries(fields)){
  const before=files[name],value=JSON.parse(before);
  for(const key of keys){if(value[key]!==null)throw Error("Identity already bound");value[key]=core;}
  const after=json(value);changed[name]=after;
  frames.push({path:name,complete_before:before,complete_after:after,before_pin:H(before),after_pin:H(after),changes:U.semanticChanges(JSON.parse(before),value)});
 }
 const leaves=frames.flatMap(f=>f.changes.map(c=>({file:f.path,...c})));
 if(leaves.length!==6||leaves.some(x=>x.before!==null||x.after!==core))throw Error("Expected six null-to-core leaves");
 changed["CORE_READBACK_RECEIPT.json"]=json(receipt);
 changed["FINAL_BINDING_DELTA.json"]=json({schema:"p196-one-four-even-final-binding-v1",required_reviewed_commit:core,source_snapshot:core,frames,changed_json_leaves:leaves,controller_source_audit_peer_workflow_unchanged:true,root_control_review:null,independent_control_review:null,activation_base:null,actual_core:receipt.actual_core,planned_core_parents:receipt.planned_core_parents,actual_parent_vector_matches_plan:receipt.actual_parent_vector_matches_plan,qualification:"Four complete frames bind six identity leaves. The full core readback and this binding delta are documentary replacements. No current control approval or activation is inferred."});
 return{files:changed,frames,changed_json_leaves:leaves};
}
