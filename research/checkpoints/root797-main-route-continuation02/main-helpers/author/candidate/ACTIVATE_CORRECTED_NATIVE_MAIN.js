async function activateMainRecoveredNative(scope,activationId){
const u=eval("("+load("root198_unwrap_code")+")"),H=eval("(function(){"+load("root198_hash_helpers_code")+"})()");
const mainRoute=load("root797_main_route_state");
if(!mainRoute||mainRoute.schema!=="p196-root797-main-cas-route-state-v1"||mainRoute.enabled!==true||mainRoute.repository!=="taco-jpg/p196-algorithm"||mainRoute.branch!=="main"||mainRoute.ref!=="refs/heads/main"||typeof mainRoute.expected_sha!=="string"||!/^[0-9a-f]{40}$/.test(mainRoute.expected_sha)||typeof mainRoute.base_tree_sha!=="string"||!/^[0-9a-f]{40}$/.test(mainRoute.base_tree_sha))throw Error("Missing explicit reviewed main route binding");
if(load("root"+scope+"_native_activation_head"))throw Error("Native already activated");
const d=load("root"+scope+"_control_descriptor"),cf=load("root"+scope+"_controller_files"),peer=load("root"+scope+"_current_control_review_raw"),prep=load("root"+scope+"_reviewed_preparation_published"),checks=load("root"+scope+"_current_peer_binding_checks");
if(!prep||!peer||!checks||checks.some(x=>!x.pass))throw Error("Missing genuine current review");
if(prep.branch!=="main"||prep.route_ref!=="refs/heads/main"||typeof prep.commit!=="string"||!/^[0-9a-f]{40}$/.test(prep.commit))throw Error("Reviewed preparation is not a main-route publication");
const routeTemplate=JSON.parse(cf["ACTIVATION.TEMPLATE.json"]);
if(routeTemplate.expected_branch!=="main"||routeTemplate.approved_runner_sha256!==H.fingerprint(cf["HOSTED_RUNNER.py"]).sha256||routeTemplate.approved_workflow_sha256!==H.fingerprint(cf["HOSTED_WORKFLOW.yml.txt"]).sha256)throw Error("Current main template and executable pins do not match");
const current=load("root"+scope+"_native_claim").task,renew=u(await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_renew({session:load("root64_private_session"),taskId:current.taskId,fence:current.fence}));
const task=renew.task;
if(!task||task.status!=="active"||task.owner!=="bowen"||task.agentNumber!==797)throw Error("No current Root797 claim");
store("root"+scope+"_native_claim",renew);
const act=JSON.parse(cf["ACTIVATION.TEMPLATE.json"]),status=cf["HOSTED_RUNNER.py"].match(/activation\["status"\] ==\s*\n?\s*"(ROOT_APPROVED_[A-Z0-9_]+)"/)?.[1];
if(!status||act.enabled!==false)throw Error("Template status mismatch");
const root=d.proposed_root||d.root,workflow=d.proposed_workflow||d.operative_workflow_path||d.workflow_path;
if(!root||!workflow)throw Error("Missing operative paths");
const ownership=load("root"+scope+"_native_ownership_event")?.event;if(!ownership)throw Error("Missing actual dedup event");
act.enabled=true;act.status=status;act.activation_id=activationId;act.approved_preparation_commit=prep.commit;
const p=H.fingerprint(peer);act.current_control_review_pin=[p.bytes,p.sha256];act.approved_task_id=task.taskId;act.task=task;
if("no_actual_activation_created" in act)act.no_actual_activation_created=false;
if("required_current_control_review" in act)act.required_current_control_review={status:"SATISFIED_BY_CURRENT_ROOT_BINDING",pin:p,preparation_commit:prep.commit};
act.prior_accounting=JSON.parse(JSON.stringify(load("root516_current_prior_accounting")));
if("required_current_source_review_pin" in act){
 const sr=load("root"+scope+"_current_source_review_raw");
 if(typeof sr!=="string"||sr.length===0)throw Error("Missing genuine current source review");
 const sp=H.fingerprint(sr);
 act.required_current_source_review_pin=[sp.bytes,sp.sha256];
 act.current_source_review={pin:sp,preparation_commit:prep.commit,qualification:"Exact genuine current source review separately bound by Root before activation."};
}
if("operative_ledger" in act)act.operative_ledger=JSON.parse(JSON.stringify(act.prior_accounting));
if("current_native_authority" in act)act.current_native_authority={owner:"bowen",agentNumber:797,taskId:task.taskId,fence:task.fence,expiresAt:task.expiresAt,activation_id:activationId,preparation_commit:prep.commit,ownership_event:ownership.seq};
const requiredOriginalScopes=({"237r1":["237t1"],"240r1":["240","240diag1"],"242r1":["242"],"Q01r1":["Q01"],"244r1":["244"],"243r1":["243"]})[scope]||[];
const originalClosures=[];
for(const oldScope of requiredOriginalScopes){
 const closed=load("root516_current_checkpoint")["original"+oldScope+"_full_failure_closed"];
 const cost=load("root516_current_prior_accounting")["unique_native"+oldScope+"_failed_reconciliation"];
 if(!closed||!cost||closed.admitted!==false||cost.counted_once!==true||typeof cost.whole_original_charge_seconds!=="string"||!closed.publication||closed.publication==="SELF_AT_PUBLICATION")throw Error("Required original failure/cost remains open:"+oldScope);
 originalClosures.push({scope:oldScope,...closed,unique_cost:cost});
 const field="original"+oldScope+"_complete_failure_and_cost_closure";
 if(field in act)act[field]={status:"SATISFIED_BY_PUBLISHED_COMPLETE_ORIGINAL_FAILURE_AND_UNIQUE_WHOLE_COST",scope:oldScope,publication:closed.publication,intake:closed.intake,unique_cost:cost};
}
if(requiredOriginalScopes.length){
 act.required_original_failure_before_activation={required:true,satisfied:true,closures:originalClosures,qualification:"Complete original failed evidence and exact once-only whole costs were independently ingested and published before this fresh activation."};
 act.current_original_failure_closures=originalClosures;
 if("required_original_failure_closure" in act)act.required_original_failure_closure={status:"SATISFIED_BY_COMPLETE_PUBLISHED_ORIGINAL_FAILURE_AND_UNIQUE_WHOLE_COST",closures:originalClosures};
}

act.deduplication={selected_target_scope_checked:true,no_other_selected_target_launch_active:true,no_observed_selected_target_acceptance:true,old70705_unknown_not_reinterpreted:true,observed_serotine_cursor:load("root198_serotine_cursor"),ownership_event:ownership.seq,scope,qualification:"First exact corrected target native under the current claim; distinct prior failed scopes are closed."};
act.current_root_ledger_observation={known_lower_bound_seconds:load("root198_current_known_lower_bound"),exact_total_seconds:null,old70705_status:"INTERRUPTED_UNKNOWN",unknown_historical_remainder:"UNQUANTIFIED",selected_target_scope:scope};
if(act.required_actual_actor)act.required_actual_actor={owner:"bowen",agentNumber:797,task:task.taskId,fence:task.fence,expiresAt:task.expiresAt};
store("root"+scope+"_native_activation",act);store("root"+scope+"_activation",act);
const cp=load("root516_current_checkpoint"),ledger=load("root516_current_prior_accounting");
if(cp.pending_actual_runs.some(x=>x.scope===scope)||ledger.current_other_in_flight_runs.some(x=>x.scope===scope))throw Error("Duplicate pending scope");
const pending={scope,module:act.target_order[0],status:"CURRENT797_REVIEWED_NATIVE_ACTIVATED_OUTCOME_PENDING",activation_id:activationId,activation_path:root+"/ACTIVATION.json",prepared_commit:prep.commit,current_control_review:p,task,run_id:null,job_id:null,activation_commit:"SELF_AT_PUBLICATION"};
cp.pending_actual_runs.push(pending);cp.current_task_claims["native"+scope]=task;cp.coordination_cursor=load("root198_serotine_cursor");
ledger.current_other_in_flight_runs.push({scope,activation_id:activationId,run_id:null,status:"OUTCOME_PENDING_NOT_YET_CHARGED",taskId:task.taskId});
store("root516_current_checkpoint",cp);store("root516_current_prior_accounting",ledger);
const files={[root+"/ACTIVATION.json"]:JSON.stringify(act,null,2)+"\n",[workflow]:cf["HOSTED_WORKFLOW.yml.txt"],"research/checkpoints/root516-current/CHECKPOINT.json":JSON.stringify(cp,null,2)+"\n","research/checkpoints/root516-current/ACCOUNTING.json":JSON.stringify(ledger,null,2)+"\n","research/checkpoints/root797-main-route-helpers01/ACTIVATE_CORRECTED_NATIVE_MAIN.js":load("root797_main_activate_corrected_native_with_closures_code")+"\n"};
const publication=await eval("("+load("root797_main_publish_reviewed_files_code")+")")("root797_main_root"+scope+"_native_activation_publication",files,"P196: activate first exact corrected native "+scope+" under fresh Root797 claim");
store("root"+scope+"_native_activation_head",publication.commit);
pending.activation_commit=publication.commit;store("root516_current_checkpoint",cp);
return{scope,head:publication.commit,task:task.taskId,fence:task.fence,expiresAt:task.expiresAt,files:publication.whole_readbacks};
}
