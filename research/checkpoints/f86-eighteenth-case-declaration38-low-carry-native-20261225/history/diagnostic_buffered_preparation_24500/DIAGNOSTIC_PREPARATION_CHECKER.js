function verifyDiagnosticPreparation(F,H){
 const C=[],check=(id,pass)=>C.push({id,pass:!!pass}),J=p=>JSON.parse(F[p]),same=(a,b)=>H.canon(a)===H.canon(b);
 const code=F["run_gate.py"],flow=F["WORKFLOW.yml"],old="history/scalar59_diagnostic_baseline/";
 for(const [file,deltaFile] of [["run_gate.py","DIAGNOSTIC_CONTROLLER_DELTA.json"],["WORKFLOW.yml","DIAGNOSTIC_WORKFLOW_DELTA.json"]]){
  const d=J(deltaFile);let forward=F[old+file],inverse=F[file];
  for(const g of d.groups){check(file+":before:"+g.id,forward.split(g.before).length-1===g.occurrences&&same(H.fingerprint(g.before),g.before_identity)&&same(H.fingerprint(g.after),g.after_identity));forward=forward.split(g.before).join(g.after);}
  for(const g of [...d.groups].reverse()){check(file+":after:"+g.id,inverse.split(g.after).length-1===g.occurrences);inverse=inverse.split(g.after).join(g.before);}
  check(file+":whole_inverse",forward===F[file]&&inverse===F[old+file]&&same(H.fingerprint(inverse),d.baseline_identity)&&same(H.fingerprint(forward),d.current_identity));
 }
 const r=J("DIAGNOSTIC_RESOURCE_DELTA.json"),n=J("DIAGNOSTIC_NATIVE_LOGGING_DELTA.json"),p=J("gate_pins.json"),status=J("PREPARATION_STATUS.json"),claim=J("ACTUAL_NATIVE_CLAIM.json").task;
 check("blocked",p.enabled===false&&p.activation_blockers.length===3&&status.complete_gate===false&&status.corrected_source===null&&status.source_review===null&&code.includes("CURRENT_DIAGNOSTIC_REVIEW_COMPLETE = False")&&code.includes('need(False, "Corrected durable marker source'));
 check("current_300",same(r.current_limits,{memory_bytes:8589934592,cpu_seconds:300,wall_seconds:300,cpus:1,stack_bytes:67108864}));
 check("historical_1200",r.historical_limits.cpu_seconds===1200&&r.historical_limits.wall_seconds===1200&&code.includes('root["resource_limits"] == ORIGINAL_LIMITS')&&code.includes('prior_pins["limits"] == ORIGINAL_LIMITS'));
 check("actual_child_measurement",code.includes("resource.getrlimit(resource.RLIMIT_CPU)")&&code.includes("resource.getrlimit(resource.RLIMIT_AS)")&&code.includes("resource.getrlimit(resource.RLIMIT_STACK)")&&code.includes("len(os.sched_getaffinity(0))")&&code.includes("stat.S_ISREG(os.fstat(1).st_mode)")&&code.includes("fcntl.fcntl(1, fcntl.F_GETFL) & os.O_APPEND"));
 check("wall_and_wrapper",code.includes(r.resource_wrapper)&&code.includes('WALL_SECONDS = LIMITS["wall_seconds"]'));
 const begin='        def stage(target, stage_name, command, new_object=None):',end='        need(len(record["targets"]) == 1 and len(record["stages"]) == 3';
 const unit=code.slice(code.indexOf(begin),code.indexOf(end)),oldCode=F[old+"run_gate.py"],oldUnit=oldCode.slice(oldCode.indexOf(begin),oldCode.indexOf(end));
 check("native_logging_only",same(H.fingerprint(unit),n.after)&&same(H.fingerprint(oldUnit),n.before)&&n.groups.length===1&&unit.replace(n.groups[0].after,n.groups[0].before)===oldUnit&&n.before.bytes===3921&&n.after.bytes===4030);
 check("absent_append_log",code.includes('need(not log.exists() and not log.is_symlink(), "Refusing an existing diagnostic stage log")')&&code.includes('with log.open("ab") as stream:'));
 check("receipt_exact",r.exact_child_receipt_line==="P196_CASE59_NATIVE_LIMITS "+H.canon(r.exact_child_receipt)+"\n"&&same(r.exact_child_receipt.observed_child_limits,{cpu_seconds:[300,300],cpus:1,memory_bytes:[8589934592,8589934592],stack_bytes:[67108864,67108864]})&&r.exact_child_receipt.parent_wall_timeout_seconds===300);
 check("real_task_snapshot",claim.taskId==="p196-r64-eighteenth-case-declaration-progress-native-59-1-1"&&claim.fence===1&&claim.agentNumber===64&&claim.owner==="bowen"&&claim.status==="active"&&claim.resultEventId===null&&claim.expiresAt-claim.updatedAt===900000);
 check("no_ready_source_claim",status.status==="BLOCKED_DIAGNOSTIC_MARKER_SOURCE_CORRECTION_REQUIRED"&&status.strict_success_log_validation_pending===true);
 check("preserved_compact_paths",flow.includes("r64-eighteenth-case-exclusion-native-evidence.zip")&&flow.includes("projection_schema':'p196-evidence-gzip-base64-v1'")&&flow.includes("name: f86-eighteenth-case-exclusion-"));
 const failed=C.filter(x=>!x.pass);
 return {schema:1,status:failed.length?"FAIL_BLOCKED_DIAGNOSTIC_PREPARATION":"PASS_BLOCKED_DIAGNOSTIC_PREPARATION_ONLY",check_count:C.length,failed:failed.length,records:C,source_approval:false,control_approval:false,native_execution:0,controller_execution:0,old_suites_reexecuted:false};
}
