function reviewGuards228(f,H){
 const rows=[],ok=(name,pass)=>rows.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),J=p=>JSON.parse(f[p]);
 const a=J("ACTIVATION.TEMPLATE.json"),i=J("INPUT_BINDINGS.json"),c=J("COUNT_JOIN_EVIDENCE.json"),r=f["HOSTED_RUNNER.py"],w=f["HOSTED_WORKFLOW.yml.txt"],obs=J("CURRENT_ACCOUNTING_OBSERVATION.json");
 ok("disabled template and exact sole target",a.enabled===false&&a.target_order.length===1&&a.target_order[0]==="OneEightLow111SmallSurvivorSuccessor"&&a.maximum_new_targets===1);
 for(const key of ["activation_id","approved_preparation_commit","current_control_review_pin","approved_task_id","task"])ok("fresh authority null "+key,a[key]===null);
 ok("input fresh authority null",Object.values(i.authority).every(v=>v===null));
 ok("fresh dedup false except permanent unknown history",same(a.deduplication,{no_other_selected_target_launch_active:false,no_observed_selected_target_acceptance:false,old70705_unknown_not_reinterpreted:true,selected_target_scope_checked:false}));
 ok("actual actor797 exact no516 impersonation",r.includes('task["owner"] == "bowen" and task["agentNumber"] == 797 and')&&!r.includes('task["agentNumber"] == 516')&&a.required_actual_actor.owner==="bowen"&&a.required_actual_actor.agentNumber===797);
 ok("fence expiry task and incomplete result guards",r.includes('task["fence"] >= 1')&&r.includes('task["taskId"] == activation["approved_task_id"]')&&r.includes('task["status"] == "active"')&&r.includes('task["resultEventId"] is None')&&r.includes('int(time.time() * 1000) < task["expiresAt"]'));
 for(const g of c.gates)ok("exact current count gate "+g.name,r.split("\n")[g.line-1]===g.text&&g.text.includes(g.selector)&&g.count===(g.name==="historical"?51:35));
 const limits={memory_bytes:8589934592,cpu_seconds:600,wall_seconds:600,stack_bytes:67108864,output_file_bytes:67108864,tooling_file_bytes:536870912,cpu_count:1};
 ok("unchanged8GiB600second1CPU limits",same(i.resources,limits)&&same(a.limits,limits)&&r.includes('RUNNER_BUDGET_NS = 750 * 10**9')&&r.includes('FINAL_RESERVE_NS = 30 * 10**9')&&i.final_reserve_seconds===30);
 ok("exact runtime19 and pinned official checker",i.runtime.toolchain==="leanprover/lean4:v4.19.0"&&i.runtime.checker_source_commit==="e11f65c651edd58d68ba260015d2bfde5102cd7f"&&i.runtime.standard_objects===1471&&i.runtime.native_runtime_records===5&&J("STANDARD_LIBRARY_PINS.json").files.length===1471);
 ok("zero provider compile replay or new mathematical credit",same(a.provider_restoration,{mode:"EXACT_ACCEPTED_OBJECT_BYTES_ONLY",accepted_modules:35,provider_compile_count:0,provider_replay_count:0,new_provider_mathematical_credit:0}));
 ok("current observed accounting5553 exact total unknown",obs.known_lower_bound_seconds==="5553.3050077439926"&&obs.exact_total_seconds===null&&obs.old70705==="INTERRUPTED_UNKNOWN"&&obs.unknown_remainder==="UNQUANTIFIED"&&obs.fresh_activation_ledger===null);
 ok("operative accounting deliberately unfilled",a.prior_accounting.all_column50_known_lower_bound_seconds===null&&a.prior_accounting.all_column50_seconds===null&&a.prior_accounting.prior_consumed_seconds===null);
 for(const [scope,count,cost]of [[225,44,"25.799398720"],[226,45,"18.644550882"]]){
  const d=J("reference/closed"+scope+"/ROOT_COMPONENT_ADMISSION.json");
  ok("closed"+scope+" exact checks and charge",d.root_independent_checks.length===count&&d.root_independent_checks.every(x=>x.pass)&&d.cost.actual_whole_wrapper_seconds===cost);
 }
 ok("workflow soleowned activation push and fixed timeout",w.includes("branches:\n      - p196-custody/f86-v163-recovery")&&w.includes("paths:\n      - "+i.proposed_root+"/ACTIVATION.json")&&w.includes("timeout-minutes: 14")&&w.includes("timeout-minutes: 13")&&w.includes("permissions: {}")&&w.includes("cancel-in-progress: false"));
 return rows;
}