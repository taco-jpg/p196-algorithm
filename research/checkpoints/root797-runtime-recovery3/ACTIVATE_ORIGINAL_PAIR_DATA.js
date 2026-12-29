async function activateOriginalPairData(){
 const u=eval("("+load("root198_unwrap_code")+")"),H=eval("(function(){"+load("root198_hash_helpers_code")+"})()");
 const p="rootPairDATA_current",d=load(p+"_descriptor"),f=load(p+"_files"),peer=load(p+"_review_raw"),prep=load(p+"_preparation_published"),checks=load(p+"_root_checks");
 if(load(p+"_activation_head"))throw Error("Pair DATA already activated");
 if(!d||!f||!peer||!prep||!checks||checks.some(x=>!x.pass))throw Error("Current genuine pair DATA authority required");
 const cp=JSON.parse(JSON.stringify(load("root516_current_checkpoint")));
 if(cp.current_data_recovery?.pair237240?.status==="CURRENT_TWO_ORIGINAL_DATA_ACTIVATED_RESULT_PENDING")throw Error("Durable pair activation already present");
 const c=load("rootDATApair237240_claim").task;
 const renewed=u(await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_renew({session:load("root64_private_session"),taskId:c.taskId,fence:c.fence}));
 store("rootDATApair237240_claim",renewed);const task=renewed.task;
 if(!task||task.owner!=="bowen"||task.agentNumber!==797||task.status!=="active"||task.resultEventId!==null)throw Error("Current pair DATA claim required");
 const a=JSON.parse(f["ACTIVATION.TEMPLATE.json"]);
 if(a.enabled!==false||JSON.stringify(a.scopes)!==JSON.stringify(["237t1","240diag1"])||a.native_runs!==0||a.provider_runs!==0||a.git_writes!==0)throw Error("Exact two DATA scopes required");
 for(const scope of a.scopes){
   const s=a.exact_original_specs[scope],obs=scope==="237t1"?cp.original237t1_failed_observation.binding:cp.diagnostic240_actual_observation.binding;
   for(const key of ["run_id","job_id","head","artifact_id","artifact_bytes","artifact_sha256"])if(s[key]!==obs[key])throw Error("Original identity "+scope+"/"+key);
 }
 const status=f["DATA_EXPORTER.py"].match(/ACTIVATION\["status"\] ==\s*"(ROOT_APPROVED_EXISTING_ARTIFACT_[A-Z0-9_]+)"/)?.[1];
 if(status!=="ROOT_APPROVED_EXISTING_ARTIFACT_DATA237T1_240DIAG1")throw Error("Pair DATA status");
 const root=d.proposed_root||d.packet_root||d.root,workflow=d.proposed_workflow||d.workflow_path||d.operative_workflow_path;
 if(!root||!workflow)throw Error("Pair DATA paths");
 const peerPin=H.fingerprint(peer);a.enabled=true;a.status=status;a.activation_id="root797-original237t1-240diag1-data-first-v1";a.approved_preparation_commit=prep.commit;a.current_data_review_pin=[peerPin.bytes,peerPin.sha256];a.task=task;a.approved_task_id=task.taskId;
 a.deduplication={scope:"Two exact completed original artifact IDs, one matrix job per scope; no native execution",serotine_cursor:load("root198_serotine_cursor"),ownership_event:19492,manager832_event:19478,manager832_acquired_neither:true,no_other_selected_export_active_observed:true};
 a.current_root_ledger_observation={known_lower_bound_seconds:load("root198_current_known_lower_bound"),exact_total_seconds:null,old70705:"INTERRUPTED_UNKNOWN",unknown_remainder:"UNQUANTIFIED",original_whole_native_costs:{"237t1":null,"240diag1":null},leaf_seconds_not_added_separately:{"237t1":"0.873744899","240diag1":"119.757671426"}};
 store(p+"_activation",a);
 cp.current_data_recovery.pair237240={status:"CURRENT_TWO_ORIGINAL_DATA_ACTIVATED_RESULT_PENDING",root,workflow,activation_id:a.activation_id,preparation:prep.commit,task,peer:peerPin,original_specs:a.exact_original_specs,activation_commit:"SELF_AT_PUBLICATION",run_id:null,ownership_event:19492,native_execution:0};
 cp.current_task_claims.dataPair237240=task;cp.coordination_cursor=load("root198_serotine_cursor");store("root516_current_checkpoint",cp);
 const files={[root+"/ACTIVATION.json"]:JSON.stringify(a,null,2)+"\n",[workflow]:f["WORKFLOW.yml.txt"],"research/checkpoints/root516-current/CHECKPOINT.json":JSON.stringify(cp,null,2)+"\n","research/checkpoints/root797-runtime-recovery3/ACTIVATE_ORIGINAL_PAIR_DATA.js":load("root797_activate_original_pair_data_code")+"\n"};
 const out=await eval("("+load("root797_publish_reviewed_files_recovered_code")+")")(p+"_activation_publication",files,"Recover two exact failed native artifacts with DATA-only matrix jobs");
 store(p+"_activation_head",out.commit);cp.current_data_recovery.pair237240.activation_commit=out.commit;store("root516_current_checkpoint",cp);
 return {...out,task:task.taskId,fence:task.fence,scopes:a.scopes};
}
