async function activateReviewedData(scope){
const u=eval("("+load("root198_unwrap_code")+")"),H=eval("(function(){"+load("root198_hash_helpers_code")+"})()"),p="root"+scope+"_data_current";
if(load(p+"_activation_head"))throw Error("DATA already activated");
const d=load(p+"_descriptor"),f=load(p+"_files"),peer=load(p+"_review_raw"),prep=load(p+"_preparation_published"),checks=load(p+"_root_checks");
if(!d||!f||!peer||!prep||!checks||checks.some(x=>!x.pass))throw Error("Missing current DATA approval");
const claim=load("rootDATA"+scope+"_claim").task,r=u(await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_renew({session:load("root64_private_session"),taskId:claim.taskId,fence:claim.fence}));store("rootDATA"+scope+"_claim",r);
if(r.task?.owner!=="bowen"||r.task?.agentNumber!==797||r.task?.status!=="active")throw Error("DATA claim unavailable");
const a=JSON.parse(f["ACTIVATION.TEMPLATE.json"]),status=f["DATA_EXPORTER.py"].match(/ACTIVATION\["status"\] ==\s*"(ROOT_APPROVED_EXISTING_ARTIFACT_[A-Z0-9_]+)"/)?.[1];
if(!status||a.enabled!==false)throw Error("DATA template invalid");
const peerPin=H.fingerprint(peer);a.enabled=true;a.status=status;a.activation_id="root797-original-"+scope+"-DATA-first-v1";a.approved_preparation_commit=prep.commit;a.current_data_review_pin=[peerPin.bytes,peerPin.sha256];a.task=r.task;a.approved_task_id=r.task.taskId;
a.deduplication={scope:"One fixed completed original "+scope+" artifact only; no native execution",serotine_cursor:load("root198_serotine_cursor"),ownership_event:load("rootDATA"+scope+"_ownership_event").event.seq,no_other_selected_artifact_export_active_observed:true};
a.current_root_ledger_observation={known_lower_bound_seconds:load("root198_current_known_lower_bound"),exact_total_seconds:null,old70705:"INTERRUPTED_UNKNOWN",unknown_remainder:"UNQUANTIFIED",original_whole_native_cost:null,compile_leaf_not_added_separately:load("root"+scope+"_actual_leaf_failure_reports")[0].stage_elapsed_seconds};
store(p+"_activation",a);
const root=d.proposed_root||d.root||d.packet_root,workflow=d.proposed_workflow||d.workflow_path||d.operative_workflow_path;
if(!root||!workflow)throw Error("Missing DATA paths");
const cp=load("root516_current_checkpoint");cp.current_data_recovery??={};cp.current_data_recovery[scope]={status:"CURRENT_DATA_ACTIVATED_RESULT_PENDING",root,workflow,activation_id:a.activation_id,preparation:prep.commit,task:r.task,peer:peerPin,original:a.exact_original_specs[scope],activation_commit:"SELF_AT_PUBLICATION",run_id:null};cp.current_task_claims["data"+scope]=r.task;store("root516_current_checkpoint",cp);
const files={[root+"/ACTIVATION.json"]:JSON.stringify(a,null,2)+"\n",[workflow]:f["WORKFLOW.yml.txt"],"research/checkpoints/root516-current/CHECKPOINT.json":JSON.stringify(cp,null,2)+"\n","research/checkpoints/root797-runtime-recovery2/ACTIVATE_REVIEWED_DATA.js":load("root797_activate_reviewed_data_code")+"\n"};
const out=await eval("("+load("root797_publish_reviewed_files_recovered_code")+")")(p+"_activation_publication",files,"P196: recover only complete original "+scope+" failure artifact; no native execution");store(p+"_activation_head",out.commit);cp.current_data_recovery[scope].activation_commit=out.commit;store("root516_current_checkpoint",cp);return{scope,...out,task:r.task.taskId};
}
