"use strict";
function receiveEightRuntime(input,H) {
 const J=x=>JSON.stringify(x,null,2)+"\n",files={},checks=[];
 const check=(id,p)=>checks.push({id,pass:!!p});
 const partial=JSON.parse(input.actual_nine_partial_record.text),scope=JSON.parse(input.current_scope);
 const leaves=input.exact_subtree_metadata.tree.filter(x=>x.type==="blob");
 check("actual-retirement",input.actual_retirement.sha==="5a2b96755fdc58cdb1c65b619d804e2217eb6b10"&&input.actual_retirement.tree.sha==="51a191bfd0160b796b2649436445f23490eb66b9");
 check("destination-absent",input.destination_previously_absent===true);
 check("actual-partial-origin",input.actual_nine_partial_record.commit===input.actual_retirement.sha&&input.actual_nine_partial_record.git_blob===H(input.actual_nine_partial_record.text).git_blob);
 check("actual-access-origin",input.actual_nine_access_record.commit===input.actual_retirement.sha&&input.actual_nine_access_record.git_blob===H(input.actual_nine_access_record.text).git_blob);
 check("valid-partial414",partial.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&partial.checks_passed===414&&partial.checks_failed===0);
 check("actual-run",partial.identity.run_id===52115152059&&partial.identity.job_id===161146927915&&partial.identity.run_attempt===1);
 check("partial-partition",partial.partition.accepted.length===3&&partial.partition.failed.length===1&&partial.partition.unattempted.length===5&&partial.partition.incomplete_unaccepted.length===0);
 check("fixed-eight",scope.targets.length===8&&scope.new_module_count===8&&scope.new_endpoint_count===8&&scope.new_native_stages===24&&scope.provider_union_count===93);
 check("three-accepted-excluded",partial.partition.accepted.every(m=>!scope.targets.some(t=>t.module===m)));
 check("scope-still-inactive",scope.status==="PREPARED_INACTIVE"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
 check("no-standalone-final-claimed",input.standalone_author_final_commit===null&&input.standalone_author_final_commit_submitted===false);
 check("complete-exact-subtree",input.exact_subtree_metadata.truncated===false&&input.exact_subtree_metadata.sha===input.prepared_complete_subtree.entry.sha);
 check("core-author-metadata",input.original_runtime_core.sha==="2c70f5ea86ed28953f46d38aba8fc8cd14861585");
 check("binding-author-metadata",input.original_runtime_binding.sha==="b128483d0e97877096b5133c1d07ee1efca98ba3"&&input.original_runtime_binding.parents.length===1&&input.original_runtime_binding.parents[0].sha===input.original_runtime_core.sha);
 for(const[name,pin]of [["runtime_integration/PUBLICATION_READBACK.json",input.prepared_author_receipt],["scope.json",H(input.current_scope)],["CONTROL_REVIEW_CONTRACT.json",H(input.current_contract)],["READINESS.json",H(input.current_readiness)]]){
  const leaf=leaves.find(x=>x.path===name);
  check("exact-copied:"+name,!!leaf&&leaf.sha===pin.git_blob&&leaf.size===pin.bytes&&leaf.mode==="100644");
 }
 check("copied-cache-exact",input.exact_subtree_metadata.tree.find(x=>x.path==="origin-cache")?.sha==="76b1baf4b026875506c41e878287587f2f87e1f3");
 check("previous-author-reproduction",input.author_reproduction.binding_checks===38&&input.author_reproduction.core.checks_passed===624&&input.author_reproduction.failed===0);
 check("operations-zero",Object.values(input.operations).every(x=>x===0));
 if(checks.some(x=>!x.pass))throw Error(JSON.stringify(checks.filter(x=>!x.pass)));
 files["runtime_receiving/PRECEDING_NINE_PARTIAL_ACCEPTANCES.json"]=input.actual_nine_partial_record.text;
 files["runtime_receiving/PRECEDING_NINE_ORIGINAL_ACCESS.json"]=input.actual_nine_access_record.text;
 files["runtime_receiving/RECEIVING_QUALIFICATION.json"]=J({
  schema:"p196-eight-runtime-receiving-qualification-v1",status:"EXACT_SUBTREE_RECEIVED_CURRENT_BINDING_PENDING",
  actual_retirement:input.actual_retirement,original_runtime_core:input.original_runtime_core,original_runtime_binding:input.original_runtime_binding,
  prepared_complete_tree:input.prepared_complete_tree,prepared_subtree:input.prepared_complete_subtree.entry.sha,
  copied_blob_count:leaves.length,all_previous_subtree_entries:input.exact_subtree_metadata.tree,
  prepared_author_receipt:input.prepared_author_receipt,standalone_author_final_commit:null,
  statement:"Every original EIGHT subtree entry is copied unchanged, including the exact prepared author receipt. No separate off-line final commit was submitted or inferred. The old contract/readiness identities remain historical until the actual receiving commit is bound in its documentary child.",
  preceding_native_outcome:{origin:input.actual_retirement.sha,path:input.actual_nine_partial_record.path,pin:H(input.actual_nine_partial_record.text),status:partial.status,identity:partial.identity,partition:partial.partition,checks_passed:414,checks_failed:0},
  whole_nine_accepted:false,eight_selection_unchanged:true,extra_provider_count:2,complete_provider_count:93,
  current_nine_source_or_control_edits:0,source_audit_edits:0,runtime_body_edits:0,provider_identity_edits:0,
  current_root_control:null,current_independent_control:null,activation_base:null,
  operations:input.operations
 });
 files["runtime_receiving/RECEIVING_CHECKS.json"]=J({schema:"p196-eight-runtime-receiving-checks-v1",status:"PASS",checks_passed:checks.length,checks_failed:0,checks,
  qualification:"Metadata, exact subtree linkage and fixed-selection checks only. The saved Root partial result was read as UTF-8 metadata; no terminal, parser, binary, original endpoint, or native process was opened."});
 return files;
}
