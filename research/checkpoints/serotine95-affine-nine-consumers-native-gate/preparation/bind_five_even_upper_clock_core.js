function bindEvenUpperClockCore(I,H,U){
 const core=I.actual_core,sha=core.sha,expected=I.expected_core_parents;
 if(!/^[a-f0-9]{40}$/.test(sha)||!U.same(core.parents.map(x=>x.sha),expected))throw Error("Actual immutable core ancestry must be authenticated");
 const result={},frames=[],json=x=>JSON.stringify(x,null,2)+"\n",paths=["scope.json","CONTROL_REVIEW_CONTRACT.json","READINESS.json","PREPARATION_MANIFEST.json"];
 for(const path of paths){
  const before=I.core_files[path],v=JSON.parse(before);
  if(path==="CONTROL_REVIEW_CONTRACT.json"){if(v.reviewed_commit!==null||v.source_snapshot!==null)throw Error("Core contract already bound");v.reviewed_commit=sha;v.source_snapshot=sha;}
  else if(path==="PREPARATION_MANIFEST.json"){if(v.source_commit!==null||v.reviewed_commit!==null)throw Error("Core manifest already bound");v.source_commit=sha;v.reviewed_commit=sha;}
  else{if(v.source_commit!==null)throw Error("Core documentary source already bound");v.source_commit=sha;}
  const after=json(v),changes=U.semanticChanges(JSON.parse(before),v);
  result[path]=after;frames.push({path,complete_before:before,complete_after:after,before:H(before),after:H(after),changes});
 }
 const leaves=frames.flatMap(f=>f.changes.map(c=>({file:f.path,...c})));
 if(leaves.length!==6||leaves.some(x=>x.before!==null||x.after!==sha))throw Error("Only six null-to-current-core leaves are permitted");
 const s=JSON.parse(result["scope.json"]),c=JSON.parse(result["CONTROL_REVIEW_CONTRACT.json"]),r=JSON.parse(result["READINESS.json"]);
 if(s.status!=="UNFROZEN"||s.activation_base!==null||s.root_control_review!==null||s.independent_control_review!==null||r.activation_allowed!==false)throw Error("Current approvals or activation were changed");
 result["CORE_READBACK_RECEIPT.json"]=json({schema:"p196-five-even-upper-clock-core-readback-v1",status:"CURRENT_CORE_COMPLETE_TEXT_READBACK_PASS",actual_core:core,actual_base:I.actual_base,expected_actual_parent_vector:expected,source_controller_audit_review_edits_after_core:false,complete_core_file_versions:I.readbacks.length,complete_readbacks:I.readbacks,exact_immutable_delta:I.core_delta,serialized_input_reproduction:I.reproduction,original_graft_subtree_unchanged:I.original_graft_subtree,original_graft_payload_reads:0,source_report_finals:I.source_report_finals,prohibited_operations:I.prohibited_operations,original196_status:"UNDECIDED"});
 result["FINAL_BINDING_DELTA.json"]=json({schema:"p196-five-even-upper-clock-final-binding-delta-v1",required_reviewed_core:sha,source_snapshot:sha,frames,changed_json_leaves:leaves,primary_documentary_frames:4,primary_changed_leaf_count:6,added_documentary_paths:["CORE_READBACK_RECEIPT.json","FINAL_BINDING_DELTA.json"],unchanged_executable_source_audit_and_genuine_reports:true,expected_changes:paths.map(path=>({path,status:"modified"})).concat([{path:"CORE_READBACK_RECEIPT.json",status:"added"},{path:"FINAL_BINDING_DELTA.json",status:"added"}]),current_control_reviews:{root:null,independent:null},activation_base:null,ref_actions:0});
 return{files:result,frames,changed_json_leaves:leaves,contract:H(result["CONTROL_REVIEW_CONTRACT.json"]),expected_documentary_path_count:6};
}
