(function verifyCorrection(input){
 const rows=[];const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function check(label,pass,detail){rows.push({label,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error(label);}
 const {before,after,copyBefore,copyAfter,groupBefore,groupAfter,envelope,run,jobs,workflowBefore,workflowAfter,callerBeforePin,callerAfterPin,artifacts}=input;
 check("before_group_matches_original_documentary_group",eq(before.accepted_after322_groups[20],groupBefore));
 check("before_copy_plan_matches_original_group",eq(copyBefore.accepted_after322_groups[20],groupBefore));
 check("after_caller_copy_plan_group_agreement",eq(after.accepted_after322_groups[20],copyAfter.accepted_after322_groups[20])&&eq(groupAfter,after.accepted_after322_groups[20]));
 check("exact_terminal_envelope_preserved",eq(groupAfter.original_terminal_metadata,envelope));
 check("run_pin_is_first_flattened_entry",eq(groupAfter.evidence[12],envelope.run));
 check("jobs_pin_is_second_flattened_entry",eq(groupAfter.evidence[13],envelope.jobs));
 const restored=JSON.parse(JSON.stringify(groupAfter));restored.evidence.splice(12,2,envelope);delete restored.original_terminal_metadata;delete restored.original_copy_group;
 check("whole_group_inverse_exact",eq(restored,groupBefore));
 for(const key of Object.keys(groupBefore))if(key!=="evidence")check("unchanged_group_field:"+key,eq(groupAfter[key],groupBefore[key]));
 for(let i=0;i<20;i++)check("previous_group_exact:"+i,eq(before.accepted_after322_groups[i],after.accepted_after322_groups[i]));
 const mutable=new Set(["accepted_after322_groups","public_files","query22_c0_remaining9_nine_tail_source02_preparation"]);
 for(const key of Object.keys(before))if(!mutable.has(key))check("unchanged_caller_field:"+key,eq(before[key],after[key]));
 for(const [path,pin]of Object.entries(before.public_files))check("old_public_pin:"+path,eq(pin,after.public_files[path]));
 for(const [path,pin]of Object.entries(after.public_files))check("strict_public_pin_shape:"+path,eq(Object.keys(pin).sort(),["bytes","sha256"]));
 let comparisons=0;
 function publicPin(pin,label){check("pin_shape:"+label,!!pin&&typeof pin.path==="string"&&typeof pin.sha256==="string"&&Number.isSafeInteger(pin.bytes)&&pin.bytes>=0);check("public_equality:"+label,eq(after.public_files[pin.path],{sha256:pin.sha256,bytes:pin.bytes}));comparisons++;}
 for(let i=0;i<after.accepted_after322_groups.length;i++){
  const g=after.accepted_after322_groups[i];
  for(const [member,pin]of Object.entries(g.records))publicPin(pin,"group"+i+"/records/"+member);
  for(let j=0;j<g.evidence.length;j++)publicPin(g.evidence[j],"group"+i+"/evidence/"+j);
  for(const [module,pair]of Object.entries(g.pairs)){publicPin(pair.source,"group"+i+"/source/"+module);publicPin(pair.encoded_object,"group"+i+"/carrier/"+module);}
 }
 check("terminal_run_id",run.id===52051893406);
 check("terminal_run_attempt",run.run_attempt===1);
 check("terminal_run_status",run.status==="completed");
 check("terminal_run_conclusion",run.conclusion==="failure");
 const job=jobs.jobs.find(j=>j.id===160944670722);
 check("terminal_exact_job_present",!!job);
 check("terminal_job_run_id",job.run_id===52051893406);
 check("terminal_job_status",job.status==="completed");
 check("terminal_job_conclusion",job.conclusion==="failure");
 check("envelope_terminal_qualification",envelope.ordinal===5&&envelope.run_status==="completed"&&envelope.job_status==="completed"&&envelope.both_terminal===true);
 check("one_workflow_hash_occurrence",workflowBefore.split(callerBeforePin.sha256).length===2);
 check("whole_workflow_forward",workflowBefore.replace(callerBeforePin.sha256,callerAfterPin.sha256)===workflowAfter);
 check("whole_workflow_inverse",workflowAfter.replace(callerAfterPin.sha256,callerBeforePin.sha256)===workflowBefore);
 check("caller_below_unchanged_cap",callerAfterPin.bytes<8*1024*1024);
 check("exact_original_group_reference",eq(groupAfter.original_copy_group,copyBefore.original_hosted_group));
 for(const pin of artifacts)if(pin.path in after.public_files)check("new_metadata_public_identity:"+pin.path,eq(after.public_files[pin.path],{sha256:pin.sha256,bytes:pin.bytes}));
 return {schema:"p196.remaining9.control02.static.v1",status:"PASS_METADATA_ONLY",checks:rows.length,public_pin_comparisons:comparisons,rows,original_calls:0,helper_calls:0,proof_calls:0,ref_actions:0,syntax_qualification:"Pure JavaScript metadata checks only; Python bodies and workflows were not executed."};
})