function recordFailure(o,H){
 const p=o.prefix,r=load(p+"_receipt"),run=load(p+"_run_detail"),leaf=r.stages.filter(s=>s.role==="leaf"),log=load(p+"_failed_source_log"),checks=[];function ok(id,x){checks.push({id,pass:!!x});if(!x)throw Error(id);}
 ok("exact_original_failed_run",run.id===o.run&&run.head_sha===o.head&&run.run_attempt===1&&run.conclusion==="failure");
 ok("exact_scoped_task",r.task.taskId===load(p+"_native_claim").task.taskId);
 ok("one_rejected_source_stage",leaf.length===1&&leaf[0].kind==="compile"&&leaf[0].returncode===1);
 ok("zero_admission",r.accepted_modules.length===0&&!r.canonical_pool_admission&&r.modules.every(m=>m.accepted===false));
 ok("no_provider_execution",r.accepted_source_recompilations_started===0&&r.accepted_provider_replays_started===0&&r.accepted_provider_stage_reruns_started===0);
 ok("final_runtime_integrity",r.runtime_inputs===1476&&r.runtime_inputs_unchanged===true&&r.final_input_integrity_errors.length===0&&leaf[0].protected_unchanged===true);
 ok("strict_flags",["-j1","-s65536","-DElab.async=false","-DwarningAsError=true","-DautoImplicit=false"].every(x=>leaf[0].command.includes(x)));
 ok("failed_object_rejected",r.modules[0].status==="FAILED_PARTIAL_COMPONENT_NOT_ACCEPTED"&&log.includes("sorryAx"));
 ok("original_full_log_hash",!load(p+"_leaf_failure").excerpt_truncated&&H.fingerprint(log).bytes===leaf[0].log.bytes&&H.fingerprint(log).sha256===leaf[0].log.sha256);
 ok("whole_charge_complete",r.current_runner_charge_seconds===o.whole&&Number(r.current_runner_charge_ns)/1e9===Number(o.whole));
 const record={schema:"p196-root797-actual-native-failure-v1",status:"REJECTED_NO_ADMISSION",scope:o.scope,run:o.run,job:o.job,head:o.head,source:H.fingerprint(load(p+"_source")),audit:H.fingerprint(load(p+"_audit")),checks,transport_checks:load(p+"_public_export").checks.length,receipt:H.fingerprint(load(p+"_public_export").files.find(x=>x.role==="complete_public_receipt").content),failed_source_log:H.fingerprint(log),exact_log_recovery:"Complete printed excerpt plus omitted final newline verified against original receipt byte count and SHA256.",actual_command:leaf[0].command,leaf_seconds:leaf[0].stage_elapsed_seconds,whole_runner_charge_seconds:r.current_runner_charge_seconds,charge_scope:r.charge_scope,artifact:load(p+"_artifacts").artifacts[0],cause:o.cause,failed_axiom_output:"Generated sorryAx from failed elaboration is rejected, never accepted.",conjecture_status:"UNRESOLVED"};store(p+"_failure_record",record);
 const ledger=load("root516_current_prior_accounting"),key="unique_native"+o.scope+"_failure_reconciliation";if(ledger[key])throw Error("Already accounted");
 const before=ledger.all_column50_known_lower_bound_seconds,after=eval("("+load("root_decimal_add_code")+")")(before,r.current_runner_charge_seconds);
 ledger[key]={status:"COMPLETE_FAILED_RUN_CHARGED_ONCE",run:o.run,head:o.head,runner_total_seconds:r.current_runner_charge_seconds,leaf_seconds_included_not_added:leaf[0].stage_elapsed_seconds,prior_known_lower:before,new_known_lower:after,exact_total_seconds:null};ledger.all_column50_known_lower_bound_seconds=after;ledger.known_lower_bound_seconds=after;store("root516_current_prior_accounting",ledger);
 const cp=load("root_current_compact_checkpoint");delete cp.active_native_scopes[o.scope];cp.failed_native_scopes[o.scope]={status:record.status,run:o.run,head:o.head,cause:o.cause,whole_runner_charge_seconds:o.whole};cp.known_native_lower_bound_seconds=after;store("root_current_compact_checkpoint",cp);
 return{checks:checks.length,whole:o.whole,lower:after,record:H.fingerprint(JSON.stringify(record,null,2)+"\n")};
}
