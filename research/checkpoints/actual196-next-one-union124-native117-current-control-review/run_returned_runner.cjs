"use strict";
function runReview(manifest,referenceTexts,metadata,H,helpers,checkers){
 const metadataPin=H(JSON.stringify(metadata,null,2)+"\n");
 const metadataPass=["bytes","sha256","git_blob"].every(k=>metadataPin[k]===manifest.actual_git_metadata_pin[k]);
 if(!metadataPass)throw Error("Actual Git metadata pin differs");
 const references=[{id:"metadata.ACTUAL_GIT_METADATA.json",pass:true,path:"ACTUAL_GIT_METADATA.json"}];
 for(const ref of manifest.references){
  const text=referenceTexts[ref.id];
  if(typeof text!=="string")throw Error("Missing whole reference "+ref.id);
  const p=H(text),pass=["bytes","sha256","git_blob"].every(k=>p[k]===ref[k]);
  references.push({id:"reference."+ref.id,pass,commit:ref.commit,path:ref.path});
 }
 if(references.some(r=>!r.pass))return {schema:"p196-native117-one-target-returned-review-v1",reference_checks:references,checks_failed:references.filter(r=>!r.pass).length,checks_passed:references.filter(r=>r.pass).length};
 const group=n=>Object.fromEntries(Object.entries(manifest.groups[n]).map(([k,id])=>[k,referenceTexts[id]]));
 const files=group("current"),baseline=group("baseline"),bindingBodies=group("binding"),members=group("members"),external=group("external"),handoff=group("handoff"),prefix=manifest.source_prefix;
 const data={files,baseline,prefix,task33_source:external.task33_source,task33_audit:external.task33_audit,task33_genuine:external.task33_genuine,descriptor:external.descriptor,members,carrierLeaves:metadata.original_carrier_leaves};
 const program={files,baseline,prefix,currentLeaves:metadata.source_leaves};
 const newOrdinaryBodies={};
 for(const [name,id] of Object.entries(manifest.groups.members)){const ref=manifest.references.find(r=>r.id===id);newOrdinaryBodies[ref.commit+":"+ref.path]=members[name];}
 for(const name of ["descriptor","task33_source","task33_genuine"]){const ref=manifest.references.find(r=>r.id===manifest.groups.external[name]);newOrdinaryBodies[ref.commit+":"+ref.path]=external[name];}
 const plan=JSON.parse(files["EXTRA_RECEIVED_TASK32_PLAN.json"]),co=plan.groups[0].case_origin;
 newOrdinaryBodies[co.commit+":"+co.path]=files[plan.groups[0].case_file];
 const cache={files,baseline,prefix,dataCommit:metadata.data_commit,dataCachePathChecks:metadata.data_cache_path_checks,currentCacheTree:metadata.source_cache_tree,currentLeaves:metadata.source_leaves,originCommitMetadata:metadata.current_origin_commit_metadata,newOrdinaryBodies,bindingBodies,coreMeta:metadata.source_commit,bindingMeta:metadata.binding_commit,currentSubtree:metadata.source_subtree,authorReceipt:JSON.parse(handoff.author_receipt),parserContract:JSON.parse(handoff.parser_contract),finalMeta:metadata.author_final_commit,finalLeaves:metadata.author_final_leaves,finalCacheTree:metadata.author_final_cache_tree};
 const results={data:checkers.checkData(data,H,helpers),program:checkers.checkProgram(program,H,helpers),cache_binding:checkers.checkCacheBinding(cache,H,helpers)};
 const passed=Object.values(results).reduce((n,r)=>n+r.checks_passed,0),failed=Object.values(results).reduce((n,r)=>n+r.checks_failed,0);
 return {schema:"p196-native117-one-target-returned-review-v1",source_core:manifest.source_core,binding_commit:manifest.binding_commit,reference_checks:references,reference_checks_passed:references.length,reference_checks_failed:0,source_control_checks_passed:passed,source_control_checks_failed:failed,checks_passed:passed+references.length,checks_failed:failed,results,
 operations:{original_requests:0,saved_original_log_body_reads:0,archive_requests:0,opaque_body_reads:0,native_processes:0,accepted_proof_replays:0,ref_mutations:0,workflow_activations:0}};
}
module.exports={runReview};
