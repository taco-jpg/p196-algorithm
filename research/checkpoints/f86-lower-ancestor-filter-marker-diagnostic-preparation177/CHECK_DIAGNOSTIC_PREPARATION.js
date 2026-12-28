
return function verifyAncestorMarkerPreparation(files,H){
const j=p=>JSON.parse(files[p]),checks=[];function ck(name,pass,details=null){checks.push({name,pass:!!pass,details});}
const runner=files['verify_three_stages.py'],delta=j('RUNNER_EXACT_DELTA.json'),map=j('INPUT_MAP_EXACT_DELTA.json'),input=j('INPUT_BINDINGS.json'),old=j('reference/BASELINE_INPUT_BINDINGS.json'),history=j('PRIOR_ATTEMPT_HISTORY.json'),oldHistory=j('reference/BASELINE_PRIOR_HISTORY.json'),plan=j('MARKER_PLAN.json'),authority=j('PRELAUNCH_AUTHORITY.json'),control=j('ROOT_CURRENT_CONTROL_REVIEW.json'),closed=j('reference/CLOSED_TIMEOUT_REPORT.json'),scope=j('DISABLED_DIAGNOSTIC_SCOPE.json');
let inverse=runner;
for(const e of [...delta.groups].reverse()){const count=inverse.split(e.to).length-1;ck('runner inverse '+e.label,count===e.count);inverse=inverse.split(e.to).join(e.from);}
ck('whole runner inverse',inverse===files['reference/BASELINE_RUNNER.py']);
ck('runner current identity',JSON.stringify(H.fingerprint(runner))===JSON.stringify(delta.current));
ck('runner baseline identity',JSON.stringify(H.fingerprint(inverse))===JSON.stringify(delta.baseline));
let stripped=files['source/LowerLongExitAncestorFilter.lean'];
for(const m of [...plan.markers].reverse()){const count=stripped.split(m.text).length-1;ck('marker removal '+m.index,count===1);stripped=stripped.replace(m.text,'');}
ck('complete source stripping inverse',stripped===files['reference/LowerLongExitAncestorFilter.lean']);
ck('canonical full identity',JSON.stringify(H.fingerprint(stripped))===JSON.stringify(plan.canonical));
ck('effective full identity',JSON.stringify(H.fingerprint(files['source/LowerLongExitAncestorFilter.lean']))===JSON.stringify(plan.instrumented));
ck('thirty markers fourteen declarations',plan.markers.length===30&&plan.declarations.length===14&&plan.marker_count===30&&plan.declaration_count===14);
ck('all four original queries exact',JSON.stringify(stripped.match(/^#print axioms .+$/gm))===JSON.stringify(files['source/LowerLongExitAncestorFilter.lean'].match(/^#print axioms .+$/gm))&&(stripped.match(/^#print axioms .+$/gm)||[]).length===4);
ck('four literal queries retained',(files['source/LowerLongExitAncestorFilterAudit.lean'].match(/^#print axioms .+$/gm)||[]).length===4);
ck('whole audit unchanged',JSON.stringify(H.fingerprint(files['source/LowerLongExitAncestorFilterAudit.lean']))===JSON.stringify(old.sources.consumer_audit.binding));
let mi=JSON.parse(JSON.stringify(input));for(const e of [...map.operations].reverse()){const path=e.pointer.slice(1).split('/').map(x=>x.replace(/~1/g,'/').replace(/~0/g,'~'));let p=mi;for(const k of path.slice(0,-1))p=p[k];const k=path[path.length-1];if(e.before_present)p[k]=e.before;else delete p[k];}
ck('whole input map inverse',JSON.stringify(mi)===JSON.stringify(old));
ck('accepted65 records unchanged',input.objects.length===65&&JSON.stringify(input.objects)===JSON.stringify(old.objects));
ck('all1476 runtime records unchanged',input.runtime_and_standard.length===1476&&JSON.stringify(input.runtime_and_standard)===JSON.stringify(old.runtime_and_standard));
ck('three effective canonical audit bindings',Object.keys(input.sources).length===3&&JSON.stringify(input.sources.canonical_source.binding)===JSON.stringify(old.sources.consumer_source.binding));
ck('existing object paths retained',input.objects.every(x=>x.path==='/workspace/scratch/uniform-lower-ancestor-filter-scalar-retry175/objects/'+x.relative_path));
ck('diagnostic output not an input',!input.objects.some(x=>x.module==='LowerLongExitAncestorFilter')&&input.diagnostic_object_used===false);
ck('past carrier diagnostic excluded',!input.objects.some(x=>x.binding.sha256===history.last_carrier_diagnostic.object.sha256)&&history.last_carrier_diagnostic.admitted===false);
ck('no unused head return objects',input.unused_head_or_return_objects_added===false&&!input.objects.some(x=>['LowerNineMatchedExitReturn','LowerNineMatchedExitHeadResolved'].includes(x.module)));
ck('source authority exact',input.source_commit==='52042a889d0adf5d7d2955828878dc9db5690e4d'&&input.source_readback==='8c8aa407d31bbdc3551bf6a752c6858ccff80f40'&&input.source_root==='research/checkpoints/f86-lower-ancestor-filter-scalar-normalization-source174'&&input.source_readback_root===input.source_root+'-readback');
ck('disabled authority and pending review',authority.native_enabled===false&&authority.root_review_complete===false&&authority.approved_preparation_commit===null&&control.current_control_approval===false);
ck('historical exact f2 snapshot',authority.agent===468&&authority.fence===2&&authority.task.fence===2&&scope.task_snapshot_is_live_authority===false);
ck('only one compile planned',authority.new_processes_allowed===1&&authority.diagnostic_only===true&&runner.includes("assert len(stages)==1")&&!runner.includes("(str(offset+2)")&&!runner.includes("(str(offset+3)"));
ck('no acceptance or downstream permission',authority.diagnostic_object_admission===false&&authority.downstream_launches_allowed===0&&authority.accepted_parent_reruns_allowed===0&&scope.planned_replay===0&&scope.planned_literal_audit===0);
ck('resource bounds unchanged',JSON.stringify(authority.limits)===JSON.stringify(closed.limits)&&authority.limits.cpu===0&&authority.limits.wall_seconds===60&&authority.limits.cpu_seconds===60&&authority.limits.memory_bytes===8589934592&&authority.limits.stack_bytes===67108864&&authority.limits.log_bytes===67108864);
ck('same strict flags',runner.includes("flags=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']"));
ck('one Popen source site',(runner.match(/subprocess\.Popen\(/g)||[]).length===1);
ck('durable exclusive consumed gate',runner.includes("open('x') as f:json.dump")&&runner.includes("'prelaunch':publication['commit']"));
ck('acyclic approval gate',runner.includes("authority['approved_preparation_commit']==publication['approved_preparation_commit']"));
ck('complete cost and cleanup engine retained',runner.includes("process.wait(timeout=float(wall))")&&runner.includes("os.killpg(process.pid,signal.SIGKILL)")&&runner.includes("report['full_history_cost_lower_bound_seconds']=str(prior+wrapper)")&&runner.includes("report['historical_first_wrapper_overhead']")===false&&history.historical_first_wrapper_overhead==='UNKNOWN');
ck('closed actual timeout exact',closed.status==='FAILED'&&closed.stages.length===1&&closed.stages[0].timed_out===true&&closed.stages[0].returncode===-9&&closed.stages[0].object===null&&Object.keys(closed.generated_objects).length===0);
ck('timeout source matches canonical',JSON.stringify(closed.sources.consumer_source.binding)===JSON.stringify(plan.canonical));
ck('current full LOWER BOUND retained',history.prior_full_history_lower_bound_seconds==='903.08337844199588'&&history.prior_full_history_lower_bound_seconds===closed.full_history_cost_lower_bound_seconds&&history.historical_first_wrapper_overhead==='UNKNOWN');
ck('comparable native retained',history.prior_comparable_native_seconds==='624.59803014299588'&&history.prior_comparable_native_seconds===closed.comparable_native_history_seconds);
ck('old failed proof history exact',JSON.stringify(history.last_failed_ancestor_filter)===JSON.stringify(oldHistory.last_failed_ancestor_filter));
ck('historical failed report schema intact',runner.includes("failed_ancestor['generated_objects']=={}")&&!runner.includes("failed_ancestor['diagnostic_objects']"));
ck('new timeout appended without overwrite',history.last_timed_out_ancestor_filter.session===39477&&history.last_failed_ancestor_filter.session===70543&&history.prior_native_attempts===oldHistory.prior_native_attempts+1);
ck('new cost added no reset',history.cost_reset===false&&authority.prior_consumed_seconds===history.prior_full_history_lower_bound_seconds&&authority.prior_comparable_native_seconds===history.prior_comparable_native_seconds);
ck('original153 untouched',JSON.stringify(history.original153_separate_ledger)===JSON.stringify(oldHistory.original153_separate_ledger)&&history.original153_ledger_is_separate===true);
ck('all accepted component receipts reused', ['CHECKED_CARRIER_REUSE.json','CHECKED_FIRST_EXIT_REUSE.json','CHECKED_LONG_EXIT_REUSE.json'].every(p=>j(p).repeat_stages_allowed===0));
ck('native preparation count zero',scope.native_starts===0&&scope.native_enabled===false&&j('CURRENT_AST_AND_HOST_OBSERVATION.json').native_runs===0);
ck('no causal claim',scope.failed_source_cause==='UNESTABLISHED'&&j('CURRENT_AST_AND_HOST_OBSERVATION.json').causal_inference==='NONE');
return {schema:1,status:checks.every(x=>x.pass)?'PASS_CURRENT_DISABLED_MARKER_DIAGNOSTIC_PREPARATION':'FAIL_CURRENT_DISABLED_MARKER_DIAGNOSTIC_PREPARATION',checked:checks.length,failed:checks.filter(x=>!x.pass).length,checks,native_calls:0,historical_suites_rerun:0,object_admission:false};
}
