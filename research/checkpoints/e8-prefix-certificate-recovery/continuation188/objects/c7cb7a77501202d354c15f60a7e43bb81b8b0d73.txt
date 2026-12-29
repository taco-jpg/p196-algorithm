function verifyQ14DiagnosticBinding(x,G){
 const checks=[],C=(name,pass)=>checks.push({name,pass:!!pass}),before=x.inverse.before,after=x.inverse.after;
 C("single_baseline_literal",x.baseline.split(before).length===2);
 C("exact_forward",x.baseline.replace(before,after)===x.corrected);
 C("exact_inverse",x.corrected.replace(after,before)===x.baseline);
 C("wrapper_context_prefix",x.wrapper.includes('run_id = "e8-native-fixed-carry625-" + plan["cohort_id"] + "-" + ctx["run_id"]'));
 C("wrapper_history_prefix",x.wrapper.includes('gate_root = root/"history"/("e8-native-fixed-carry625-"+plan["cohort_id"]+"-"+ctx["run_id"])'));
 C("context_carries_same_id",x.wrapper.includes('"native_run_id":run_id'));
 C("same_cohort",x.plan.cohort_id==="fourteen_boundary03");
 C("valid_cohort",/^[a-z][a-z0-9_]{0,31}$/.test(x.plan.cohort_id));
 for(const line of [
 'need(context["native_run_id"] == native_id and context["controller_sha256"] == GATE,',
 'need(master["native_run_id"] == native_id and master["native_history_root"] == str(history),',
 'gate = history / native_id','MAX_METADATA = 16 * 1024**2','MAX_LOG = 128 * 1024',
 'resource.setrlimit(resource.RLIMIT_AS, (256 * 1024**2,) * 2)',
 'resource.setrlimit(resource.RLIMIT_CPU, (5, 5))','signal.setitimer(signal.ITIMER_REAL, 10)',
 'need(master["status"] in ("failed", "running", "starting"), "failure-display-only")',
 'need(action in master["actions"] and action["name"] == stage, "original-stage-binding")',
 'need(digest(log) == action["log_sha256"], "original-log-digest-mismatch")',
 'need(snapshot(master_path.lstat()) == master_snapshot, "master-changed-during-display")'
 ])C("unchanged."+line,x.baseline.includes(line)&&x.corrected.includes(line));
 C("diagnostic_only",!x.corrected.includes("subprocess")&&!x.corrected.includes("exec(")&&!x.corrected.includes("eval("));
 C("no_evidence_writes",!x.corrected.includes("write_text")&&!x.corrected.includes("write_bytes")&&!x.corrected.includes('open(path, "w"'));
 C("no_remote_or_archive_calls",!x.corrected.includes("urllib")&&!x.corrected.includes("requests.")&&!x.corrected.includes("zipfile"));
 C("baseline_identity",G.textPin(x.baseline).git_blob==="88b6d3ac763062c2d1a16823c40bdc7407fe96ab");
 C("wrapper_identity",G.textPin(x.wrapper).git_blob==="9c5450681a9124337d615fd18c3409963ae88430");
 return{schema:"p196.q14-native03.diagnostic-prefix-correction.checks.v1",status:checks.every(c=>c.pass)?"PASS_STATIC_BINDING_ONLY":"FAIL",passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),checks};
}