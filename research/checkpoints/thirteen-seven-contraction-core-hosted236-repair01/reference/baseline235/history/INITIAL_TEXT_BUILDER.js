function build235Controllers(baseRunner,baseWorkflow,target,H){
 const runnerGroups=[],workflowGroups=[];
 function edit(text,id,before,after,count,groups){
  const got=text.split(before).length-1;
  if(got!==count)throw new Error(id+": expected "+count+" occurrences, got "+got);
  groups.push({id,before,after,occurrences:count});
  return text.split(before).join(after);
 }
 let r=baseRunner,w=baseWorkflow;
 r=edit(r,"new_target_purpose",'"""Sole generic232 seven-to-lower-four core with36 original accepted providers; no provider replay, repository build, ref write, or credential use."""','"""Sole corrected235 thirteen-eight successor with36 original accepted providers; no provider replay, repository build, ref write, or credential use."""',1,runnerGroups);
 r=edit(r,"fresh_packet",'PACKET = "research/checkpoints/small-seven-lower-four-core-hosted232"','PACKET = "research/checkpoints/thirteen-eight-successor-core-hosted235"',1,runnerGroups);
 const line=r.match(/^TARGETS = .+$/m)[0];
 r=edit(r,"corrected235_source_full_audit_queries_and_genuine_authority",line,"TARGETS = "+JSON.stringify([target]),1,runnerGroups);
 r=edit(r,"fresh_result_schema",'"p196-small-seven-lower-four-native232-result-v1"','"p196-thirteen-eight-successor-native235-result-v1"',1,runnerGroups);
 r=edit(r,"fresh_pass_status",'"PASS_SMALL_SEVEN_LOWER_FOUR_CORE"','"PASS_THIRTEEN_EIGHT_SUCCESSOR_CORE"',1,runnerGroups);
 r=edit(r,"fresh_required_approval_status",'"ROOT_APPROVED_SMALL_SEVEN_LOWER_FOUR_CORE_ACCEPTED_OBJECTS_ONLY"','"ROOT_APPROVED_THIRTEEN_EIGHT_SUCCESSOR_CORE_ACCEPTED_OBJECTS_ONLY"',1,runnerGroups);
 w=edit(w,"fresh_title_and_step_description","small seven lower four","thirteen eight successor",2,workflowGroups);
 w=edit(w,"fresh_packet_paths","research/checkpoints/small-seven-lower-four-core-hosted232","research/checkpoints/thirteen-eight-successor-core-hosted235",2,workflowGroups);
 w=edit(w,"fresh_workflow_concurrency_workdir_artifact_scope","small-seven-lower-four","thirteen-eight-successor",5,workflowGroups);
 w=edit(w,"new_runner_sha256",H.fingerprint(baseRunner).sha256,H.fingerprint(r).sha256,2,workflowGroups);
 for(const[current,old,groups]of [[r,baseRunner,runnerGroups],[w,baseWorkflow,workflowGroups]]){
  let back=current;for(const g of [...groups].reverse()){if(back.split(g.after).length-1!==g.occurrences)throw new Error("Inverse occurrence "+g.id);back=back.split(g.after).join(g.before);}
  if(back!==old)throw new Error("Whole inverse mismatch");
 }
 return{runner:r,workflow:w,delta:{schema:"p196-sole235-exact-controller-delta-v1",baseline_runner:H.fingerprint(baseRunner),current_runner:H.fingerprint(r),baseline_workflow:H.fingerprint(baseWorkflow),current_workflow:H.fingerprint(w),runner_groups:runnerGroups,workflow_groups:workflowGroups,whole_forward_inverse:true,qualification:"Only target/source/audit/query/provenance constants and sole235 scope labels,paths,hashes,statuses change. Native stage/parser/resource/runtime/restoration/cleanup/authority functions remain exact to actually admitted232."}};
}