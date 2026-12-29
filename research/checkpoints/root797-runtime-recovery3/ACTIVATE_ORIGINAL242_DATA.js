async function activateOriginal242Data(){
 const u=eval("("+load("root198_unwrap_code")+")"),H=eval("(function(){"+load("root198_hash_helpers_code")+"})()"),p="root242_data",d=load(p+"_author_descriptor"),f=load(p+"_current_files"),peer=load(p+"_review_raw"),prep=load(p+"_preparation_published"),checks=load(p+"_root_checks");
 if(load(p+"_activation_head"))throw Error("Original242 DATA already activated");
 if(!d||!f||!peer||!prep||!checks||checks.some(x=>!x.pass))throw Error("Genuine current242 DATA authority required");
 const cp=JSON.parse(JSON.stringify(load("root516_current_checkpoint")));
 if(cp.original242_full_failure_closed||cp.current_data_recovery?.original242?.status==="CURRENT_ORIGINAL242_DATA_ACTIVATED_RESULT_PENDING")throw Error("Original242 DATA already complete or activated");
 const c=load(p+"_claim").task,renewed=u(await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_renew({session:load("root64_private_session"),taskId:c.taskId,fence:c.fence})),task=renewed.task;
 if(!task||task.owner!=="bowen"||task.agentNumber!==797||task.status!=="active"||task.resultEventId!==null)throw Error("Current same-task242 DATA claim required");store(p+"_claim",renewed);
 const a=JSON.parse(f["ACTIVATION.TEMPLATE.json"]),spec=a.exact_original_specs["242"],obs=load("root242_native_run_binding");
 if(a.enabled!==false||JSON.stringify(a.scopes)!==JSON.stringify(["242"])||a.native_runs!==0||a.provider_runs!==0||a.git_writes!==0)throw Error("Sole242 DATA scope required");
 for(const key of ["run_id","job_id","head","artifact_id","artifact_bytes","artifact_sha256"])if(spec[key]!==obs[key])throw Error("Original242 identity:"+key);
 if(H.canon(a.exact_original_specs)!==H.canon(load(p+"_exact_specs")))throw Error("Genuine exact specs mismatch");
 const status=f["DATA_EXPORTER.py"].match(/ACTIVATION\["status"\] ==\s*"(ROOT_APPROVED_EXISTING_ARTIFACT_[A-Z0-9_]+)"/)?.[1];
 if(status!=="ROOT_APPROVED_EXISTING_ARTIFACT_DATA242")throw Error("Current242 DATA status");
 const root=d.proposed_root,workflow=d.operative_workflow_path,peerPin=H.fingerprint(peer),own=load(p+"_ownership_event").event;
 if(!own||!root||!workflow)throw Error("Owned DATA paths required");
 a.enabled=true;a.status=status;a.activation_id="root797-original242-complete-data-first-v1";a.approved_preparation_commit=prep.commit;a.current_data_review_pin=[peerPin.bytes,peerPin.sha256];a.task=task;a.approved_task_id=task.taskId;
 a.deduplication={scope:"Only exact completed original242 artifact; one DATA matrix job; no native execution",serotine_cursor:load("root198_serotine_cursor"),ownership_event:own.seq,no_other_selected_export_active_observed:true,other_Q01_recovery_separately_requested_from832:true};
 a.current_root_ledger_observation={known_lower_bound_seconds:load("root198_current_known_lower_bound"),exact_total_seconds:null,old70705:"INTERRUPTED_UNKNOWN",unknown_remainder:"UNQUANTIFIED",original_whole_native_costs:{"242":null},leaf_seconds_not_added_separately:{"242":"25.850446370"}};
 store(p+"_activation",a);
 cp.current_data_recovery.original242={status:"CURRENT_ORIGINAL242_DATA_ACTIVATED_RESULT_PENDING",root,workflow,activation_id:a.activation_id,preparation:prep.commit,task,peer:peerPin,original_specs:a.exact_original_specs,activation_commit:"SELF_AT_PUBLICATION",run_id:null,ownership_event:own.seq,native_execution:0};
 cp.current_task_claims.data242=task;cp.coordination_cursor=load("root198_serotine_cursor");store("root516_current_checkpoint",cp);
 const files={[root+"/ACTIVATION.json"]:JSON.stringify(a,null,2)+"\n",[workflow]:f["WORKFLOW.yml.txt"],"research/checkpoints/root516-current/CHECKPOINT.json":JSON.stringify(cp,null,2)+"\n","research/checkpoints/root797-runtime-recovery3/ACTIVATE_ORIGINAL242_DATA.js":load("root797_activate_original242_data_code")+"\n"};
 const out=await eval("("+load("root797_publish_reviewed_files_recovered_code")+")")(p+"_activation_publication",files,"Recover exact original242 failure data without rerunning Lean");
 store(p+"_activation_head",out.commit);cp.current_data_recovery.original242.activation_commit=out.commit;store("root516_current_checkpoint",cp);
 return {...out,task:task.taskId,fence:task.fence,scopes:a.scopes};
}
