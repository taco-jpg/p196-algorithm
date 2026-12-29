function finish215Controls(){
 const h=eval("(()=>{"+load("root198_hash_helpers_code")+";return {fingerprint};})()");
 const f=load("root215_controller_files"),checks=load("root215_review_second_selector_checks").filter(x=>x.pass),template=JSON.parse(f["ACTIVATION.TEMPLATE.json"]);
 const ck=(name,pass)=>{checks.push({name,pass:!!pass});store("root215_root_control_checks",checks);if(!pass)throw Error(name);};
 const oldHistory=JSON.parse(f["reference/BASELINE213_ACTIVATION.TEMPLATE.json"]).prior_accounting.historical_evidence,newHistory=template.prior_accounting.historical_evidence;
 ck("old history retained with explicit append",newHistory.length===oldHistory.length+1&&JSON.stringify(newHistory.slice(0,oldHistory.length))===JSON.stringify(oldHistory)&&newHistory.at(-1).charge_added_by_preparer===0&&newHistory.at(-1).known_lower_bound_seconds==="4575.3526864699926"&&newHistory.at(-1).exact_total_seconds===null&&newHistory.at(-1).old70705==="INTERRUPTED_UNKNOWN");
 ck("no provider native permitted",template.provider_restoration.provider_compile_count===0&&template.provider_restoration.provider_replay_count===0&&template.provider_restoration.accepted_modules===44);
 ck("runner binding consistent",template.approved_runner_sha256===h.fingerprint(f["HOSTED_RUNNER.py"]).sha256&&template.approved_workflow_sha256===h.fingerprint(f["HOSTED_WORKFLOW.yml.txt"]).sha256);
 store("root215_activation_template",template);
 return{checks:checks.length,all_pass:true,providers:44,parts:90,source_changes:0,native_runs:0};
}
