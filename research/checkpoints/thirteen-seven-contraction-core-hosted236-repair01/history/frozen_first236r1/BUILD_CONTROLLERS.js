function build236Repair01Controllers(baseRunner,baseWorkflow,target,H){
 const runnerGroups=[],workflowGroups=[];
 function edit(text,id,before,after,count,groups){const got=text.split(before).length-1;if(got!==count)throw Error(id+":expected"+count+",got"+got);groups.push({id,before,after,occurrences:count});return text.split(before).join(after);}
 let r=baseRunner,w=baseWorkflow;
 r=edit(r,"repair_scope_purpose",'"""Sole236 thirteen-seven contraction with36 original accepted providers; no provider replay, repository build, ref write, or credential use."""','"""Sole236repair01 thirteen-seven contraction with36 original accepted providers; no provider replay, repository build, ref write, or credential use."""',1,runnerGroups);
 r=edit(r,"fresh_repair_packet",'PACKET = "research/checkpoints/thirteen-seven-contraction-core-hosted236"','PACKET = "research/checkpoints/thirteen-seven-contraction-core-hosted236-repair01"',1,runnerGroups);
 r=edit(r,"repaired_source_and_genuine_composite_authority",r.match(/^TARGETS = .+$/m)[0],"TARGETS = "+JSON.stringify([target]),1,runnerGroups);
 r=edit(r,"fresh_repair_result_schema",'"p196-thirteen-seven-contraction-native236-result-v1"','"p196-thirteen-seven-contraction-native236repair01-result-v1"',1,runnerGroups);
 r=edit(r,"fresh_repair_pass_status",'"PASS_THIRTEEN_SEVEN_CONTRACTION_CORE"','"PASS_THIRTEEN_SEVEN_CONTRACTION_REPAIR01_CORE"',1,runnerGroups);
 r=edit(r,"fresh_repair_approval_status",'"ROOT_APPROVED_THIRTEEN_SEVEN_CONTRACTION_CORE_ACCEPTED_OBJECTS_ONLY"','"ROOT_APPROVED_THIRTEEN_SEVEN_CONTRACTION_REPAIR01_CORE_ACCEPTED_OBJECTS_ONLY"',1,runnerGroups);
 w=edit(w,"repair_title_and_step","thirteen seven contraction","thirteen seven contraction repair01",2,workflowGroups);
 w=edit(w,"fresh_workflow_artifact_output_paths","thirteen-seven-contraction","thirteen-seven-contraction-repair01",7,workflowGroups);
 w=edit(w,"fresh_repair_packet_locations","research/checkpoints/thirteen-seven-contraction-repair01-core-hosted236","research/checkpoints/thirteen-seven-contraction-core-hosted236-repair01",2,workflowGroups);
 w=edit(w,"exact_repair_runner_hash",H.fingerprint(baseRunner).sha256,H.fingerprint(r).sha256,2,workflowGroups);
 for(const [current,old,groups]of[[r,baseRunner,runnerGroups],[w,baseWorkflow,workflowGroups]]){let v=current;for(const g of [...groups].reverse()){if(v.split(g.after).length-1!==g.occurrences)throw Error("inverse "+g.id);v=v.split(g.after).join(g.before);}if(v!==old)throw Error("whole inverse");}
 return {runner:r,workflow:w,delta:{schema:"p196-sole236repair01-exact-controller-delta-v1",baseline_runner:H.fingerprint(baseRunner),current_runner:H.fingerprint(r),baseline_workflow:H.fingerprint(baseWorkflow),current_workflow:H.fingerprint(w),runner_groups:runnerGroups,workflow_groups:workflowGroups,whole_forward_inverse:true,qualification:"Exact actually failed236 controls are preserved. Only repaired source/provenance and fresh repair scope/path/status/hash constants change. Full native stage/query/resource/runtime/restoration/cleanup and task gates are unchanged; actual full original failure custody/cost is a mandatory unresolved preactivation requirement."}};
}
