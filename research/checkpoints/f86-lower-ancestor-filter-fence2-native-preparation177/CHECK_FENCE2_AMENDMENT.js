function checkFence2Amendment(files,H) {
 const records=[];const check=(name,value)=>{records.push({name,pass:!!value});};
 const json=p=>JSON.parse(files[p]),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const d=json("FENCE2_EXACT_DELTA.json"),claim=json("ACTUAL_NATIVE_CLAIM.json");
 const template=json("PRELAUNCH_AUTHORITY.template.json"),oldTemplate=json("reference/FENCE1_AUTHORITY_TEMPLATE.json");
 const recovered=json("reference/ROOT_RECOVERY_CLAIMS.json").root166_lower_matched_ports_claim.task;
 let current=files["reference/FENCE1_RUNNER.py"];
 check("exactly_two_assertion_operations",d.operations.length===2);
 for(const [i,op]of d.operations.entries()){
  check("unique_fence_assertion_"+i,current.split(op.before).length===2);
  current=current.replace(op.before,op.after);
 }
 check("whole_forward_runner",current===files["verify_three_stages.py"]);
 let reverse=current;
 for(const op of [...d.operations].reverse())reverse=reverse.replace(op.after,op.before);
 check("whole_reverse_runner",reverse===files["reference/FENCE1_RUNNER.py"]);
 check("current_runner_identity",same(H.fingerprint(current),d.current_binding));
 check("exact_actual_claim",same(claim,recovered));
 check("root468_owned_active_fence2",claim.agentNumber===468&&claim.owner==="bowen"&&claim.fence===2&&claim.status==="active"&&claim.taskId==="p196-f86-lower-nine-first-matched-exit-carry-ports");
 check("exact_template_claim",same(template.task,claim)&&template.fence===2);
 check("disabled_template",template.native_enabled===false&&template.root_review_complete===false&&template.approved_preparation_commit===null);
 const back=JSON.parse(JSON.stringify(template));back.fence=oldTemplate.fence;back.task=oldTemplate.task;
 check("whole_template_two_field_inverse",same(back,oldTemplate));
 for(const [p,pin]of Object.entries(json("UNCHANGED_BINDINGS.json").files))check("unchanged_"+p,same(H.fingerprint(files[p]),pin));
 const scope=json("PREPARATION_SCOPE.json"),hist=json("PRIOR_ATTEMPT_HISTORY.json");
 check("scope_exact_current_claim",same(scope.task_snapshot,claim));
 check("no_authority_or_execution",scope.native_enabled===false&&scope.native_calls===0&&scope.fresh_root_authority_pending===true&&scope.new_current_controls_pending===true);
 check("old_fence1_unstarted_and_blocked",scope.historical_fence1_native_starts===0&&scope.old_fence1_authority_must_not_launch===true&&d.old_enabled.native_starts===0);
 check("same_lower_cost_history",hist.prior_full_history_lower_bound_seconds==="832.00232754599588"&&hist.prior_comparable_native_seconds==="564.53848449399588"&&hist.historical_first_wrapper_overhead==="UNKNOWN"&&hist.cost_reset===false);
 check("same_limits",same(template.limits,oldTemplate.limits)&&same(scope.limits,template.limits));
 check("same_one_attempt_stop_and_parent_policy",template.one_attempt_only===true&&template.stop_on_first_failure===true&&template.new_processes_allowed===3&&template.accepted_parent_reruns_allowed===0);
 check("separate_original153_ledger",hist.original153_separate_ledger.consumed_seconds==="1177.128410577997596"&&hist.original153_separate_ledger.residual_seconds==="22.871589422002404"&&hist.original153_separate_ledger.new_authority===false);
 check("actual_recovery_commit",json("CLAIM_RECOVERY_BINDING.json").commit==="8b32e7ac7b338c7f3152a07d666b50f5b96dbbfa");
 const failed=records.filter(x=>!x.pass);
 return {schema:1,status:failed.length?"FAIL":"PASS_DISABLED_FENCE2_AMENDMENT",checks:records.length,failed:failed.length,records,historical_suites_rerun:0,native_calls:0,source_mutations:0};
}
return {checkFence2Amendment};
