function deriveNativeControls(input,pin){
 const before=JSON.parse(input.baselinePlanText);
 if(JSON.stringify(before,null,2)+"\n"!==input.baselinePlanText)throw Error("baseline JSON formatting not exact");
 const after=JSON.parse(input.baselinePlanText),changes=[];
 const get=(o,p)=>p.reduce((x,k)=>x[k],o);
 const set=(o,p,v)=>{let x=o;for(const k of p.slice(0,-1))x=x[k];x[p[p.length-1]]=v;};
 const change=(path,value,reason)=>{const old=get(after,path);if(JSON.stringify(old)===JSON.stringify(value))throw Error("unchanged requested "+path.join("."));changes.push({path,old_value:old,new_value:value,reason});set(after,path,value);};
 change(["branch"],input.branch,"Fresh root-owned native branch.");
 for(const key of ["content_transport","delta_parts_reconstruction","packer"])change(["helpers",key,"path"],input.controlDirectory+"/"+before.helpers[key].path.split("/").pop(),"Deploy unchanged helper bytes at the fresh control path.");
 change(["proof","endpoint_count"],9,"Exactly four plus two plus three printed endpoints.");
 change(["proof","endpoint_counts"],[4,2,3],"Retain ordered printed endpoint counts.");
 change(["proof","plan_bytes"],input.actualPlan.bytes,"Exact observed frozen source plan.");
 change(["proof","plan_path"],input.actualPlanPath,"Exact observed frozen source plan path.");
 change(["proof","plan_sha256"],input.actualPlan.sha256,"Exact observed frozen source plan hash.");
 change(["proof","source_bundle"],input.actualBundle,"Exact preserved original source bundle identity.");
 change(["proof","source_commit"],input.actualCommit,"Observed immutable source commit.");
 change(["proof","source_tree"],input.actualTree,"Observed immutable source tree.");
 change(["proof","target_order"],input.targetOrder,"Only the frozen three-source nine-endpoint cohort.");
 change(["workflow_path"],input.workflowPath,"Fresh workflow identity.");
 change(["wrapper","path"],input.controlDirectory+"/hosted_scalar_moving622_wrapper.py","Deploy unchanged wrapper bytes.");
 change(["cohort_id"],input.cohortId,"Fresh valid native result prefix identity.");
 change(["scope"],input.scope,"Replace baseline-only cohort provenance by the exact frozen9 source,100 accepted records,two internal edges,and null future results.");
 const afterText=JSON.stringify(after,null,2)+"\n",planPin=pin(afterText);
 let wf=input.baselineWorkflowText;const groups=[];
 const replace=(oldText,newText,reason)=>{const count=wf.split(oldText).length-1;if(count<1||wf.includes(newText))throw Error("literal derivation ambiguity "+oldText);groups.push({old_text:oldText,new_text:newText,count,reason});wf=wf.split(oldText).join(newText);};
 replace("name: E8 PhaseElevenCarrySixth05 strict verification","name: E8 Adjacent18 NineBalance Interval first strict verification","Current display title.");
 replace("e8-hosted-phase-eleven-carry-sixth05",input.branch.slice("research/".length),"Fresh branch,job,artifact and workflow identities.");
 replace("e8_hosted_phase_eleven_carry_sixth05_v1",input.controlDirectory.split("/").pop(),"Fresh fixed control directory.");
 replace("reports/research/EightPhaseElevenAlpha05Source01/52037997267",input.actualSourcePrefix,"Observed collected source prefix.");
 replace("phase_eleven_carry_sixth_source.bundle",input.actualBundle.path.split("/").pop(),"Observed source bundle basename.");
 replace(input.baselinePlanPin.sha256,planPin.sha256,"Exact current wrapper-plan digest.");
 replace("Three repaired PhaseElevenCarrySixth03 targets through the unchanged strict gate","Three frozen Adjacent18 NineBalance Interval targets through the unchanged strict gate","Exact current target caption.");
 let reverse=JSON.parse(afterText);for(const x of [...changes].reverse()){if(JSON.stringify(get(reverse,x.path))!==JSON.stringify(x.new_value))throw Error("JSON reverse precondition");set(reverse,x.path,x.old_value);}
 if(JSON.stringify(reverse,null,2)+"\n"!==input.baselinePlanText)throw Error("JSON inverse");
 let inverseWorkflow=wf;for(const x of [...groups].reverse()){if(inverseWorkflow.split(x.new_text).length-1!==x.count)throw Error("workflow inverse count");inverseWorkflow=inverseWorkflow.split(x.new_text).join(x.old_text);}
 if(inverseWorkflow!==input.baselineWorkflowText)throw Error("workflow inverse");
 return {plan:{text:afterText,value:after,pin:planPin},workflow:{text:wf,pin:pin(wf)},inverse:{schema:"e8-frozen9-native-exact-control-inverse-v1",baseline_plan:input.baselinePlanPin,current_plan:planPin,baseline_workflow:input.baselineWorkflowPin,current_workflow:pin(wf),wrapper_plan:{changes,count:changes.length,format:"JSON.stringify(value,null,2)+LF",forward_exact:true,reverse_exact:true},workflow:{groups,count:groups.length,forward_exact:true,reverse_exact:true},helper_bytes_changed:0,resource_fields_changed:0,proof_gate_algorithm_changed:false}};
}
