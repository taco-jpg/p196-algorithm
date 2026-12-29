function check226IdentityAmendment(oldFiles,currentFiles,H) {
 const out=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function ck(label,pass){out.push({label,pass:!!pass});}
 const oldRunner=oldFiles["HOSTED_RUNNER.py"],runner=currentFiles["HOSTED_RUNNER.py"];
 const oldWorkflow=oldFiles["HOSTED_WORKFLOW.yml.txt"],workflow=currentFiles["HOSTED_WORKFLOW.yml.txt"];
 const delta=JSON.parse(currentFiles["EXACT_IDENTITY_AMENDMENT.json"]);
 const originalDelta=JSON.parse(oldFiles["EXACT_CONTROLLER_DELTA.json"]),composed=JSON.parse(currentFiles["EXACT_CONTROLLER_DELTA.json"]);
 ck("one previous exact516 guard",oldRunner.split('task["agentNumber"] == 516').length-1===1);
 ck("one current exact797 guard",runner.split('task["agentNumber"] == 797').length-1===1);
 ck("no remaining current516 task guard",!runner.includes('task["agentNumber"] == 516'));
 ck("whole runner inverse changes only identity",runner.replace('task["agentNumber"] == 797','task["agentNumber"] == 516')===oldRunner);
 ck("runner length unchanged",H.fingerprint(runner).bytes===H.fingerprint(oldRunner).bytes);
 ck("runner amendment before pin",eq(delta.runner_group.whole_before,H.fingerprint(oldRunner)));
 ck("runner amendment after pin",eq(delta.runner_group.whole_after,H.fingerprint(runner)));
 ck("owner remains exact bowen",runner.includes('task["owner"] == "bowen" and task["agentNumber"] == 797'));
 ck("all original12 runner delta groups reused exactly",eq(composed.runner.slice(0,-1),originalDelta.runner));
 ck("one additional identity delta group",composed.runner.length===13&&eq(composed.runner.at(-1),delta.runner_group));
 ck("two workflow current runner pins",workflow.split(H.fingerprint(runner).sha256).length-1===2);
 ck("whole workflow inverse changes only runner pins",workflow.split(H.fingerprint(runner).sha256).join(H.fingerprint(oldRunner).sha256)===oldWorkflow);
 ck("workflow amendment old pin",eq(delta.workflow_group.whole_before,H.fingerprint(oldWorkflow)));
 ck("workflow amendment current pin",eq(delta.workflow_group.whole_after,H.fingerprint(workflow)));
 ck("all original5 workflow groups reused exactly",eq(composed.workflow.slice(0,-1),originalDelta.workflow));
 ck("one additional dependent pin group",composed.workflow.length===6&&eq(composed.workflow.at(-1),delta.workflow_group));
 const oldTemplate=JSON.parse(oldFiles["ACTIVATION.TEMPLATE.json"]),template=JSON.parse(currentFiles["ACTIVATION.TEMPLATE.json"]);
 ck("current template runner pin",template.approved_runner_sha256===H.fingerprint(runner).sha256);
 ck("current template workflow pin",template.approved_workflow_sha256===H.fingerprint(workflow).sha256);
 const t=JSON.parse(JSON.stringify(template));t.approved_runner_sha256=oldTemplate.approved_runner_sha256;t.approved_workflow_sha256=oldTemplate.approved_workflow_sha256;
 ck("only two template hash values change",eq(t,oldTemplate));
 ck("template whole forward/inverse reported",delta.template.whole_forward_exact===true&&delta.template.whole_inverse_exact===true);
 ck("template exact two metadata operations",delta.template.operations.length===2);
 const oldInput=JSON.parse(oldFiles["INPUT_BINDINGS.json"]),input=JSON.parse(currentFiles["INPUT_BINDINGS.json"]),inverted=JSON.parse(JSON.stringify(input));
 for(const key of ["runner","workflow","activation_template"]){
   ck("updated input whole pin "+key,eq(input.pins[key],H.fingerprint(currentFiles[input.pin_paths[key]])));
   inverted.pins[key]=oldInput.pins[key];
 }
 ck("only three dependent input fingerprint records change",eq(inverted,oldInput));
 ck("input complete forward/inverse reported",delta.input.whole_forward_exact===true&&delta.input.whole_inverse_exact===true);
 ck("source code remains exact",currentFiles["source/SixElevenFutureSupport.lean.txt"]===oldFiles["source/SixElevenFutureSupport.lean.txt"]);
 ck("complete literal audit remains exact",currentFiles["source/SixElevenFutureSupportAudit.lean.txt"]===oldFiles["source/SixElevenFutureSupportAudit.lean.txt"]);
 for(const path of ["ACCEPTED_OBJECT_IDENTITIES_50.json","CLOSED_ACCEPTED_OBJECT_MANIFEST.json","SOURCE_IMPORT_CLOSURE.json","STANDARD_LIBRARY_PINS.json","PUBLIC_EVIDENCE_EXPORT.py","PRESERVED_HISTORY.json","CURRENT_ACCOUNTING_OBSERVATION.json","reference/actual221/LEAN_VERIFICATION.redacted.json","reference/actual221/ROOT_COMPONENT_ADMISSION.json","reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json","reference/source_peer/PEER_COMPLETE.json","reference/source_peer/PEER_READBACK.json"])
   ck("unaffected complete body reused "+path,currentFiles[path]===oldFiles[path]);
 for(const path of ["HOSTED_RUNNER.py","HOSTED_WORKFLOW.yml.txt","ACTIVATION.TEMPLATE.json","INPUT_BINDINGS.json","EXACT_CONTROLLER_DELTA.json","AUTHOR_CONTROL_CHECKER.js","AUTHOR_CONTROL_OBSERVATIONS.json","AUTHOR_CONTROL_REPORT.json","AUTHOR_DATA_INPUT_RECIPE.json","AUTHOR_OBSERVATION_HISTORY.json","README.md"])
   ck("original516 complete preimage retained "+path,currentFiles["history/agent516/"+path]===oldFiles[path]);
 const observations=JSON.parse(oldFiles["AUTHOR_CONTROL_OBSERVATIONS.json"]);
 ck("original231 passing observations reused",observations.passed===231&&observations.failed.length===0);
 ck("fresh activation still disabled",template.enabled===false&&template.activation_id===null&&template.task===null&&template.approved_task_id===null&&template.current_control_review_pin===null);
 ck("fresh operative ledger remains null",template.prior_accounting.all_column50_known_lower_bound_seconds===null&&template.prior_accounting.all_column50_seconds===null);
 ck("recovery identity assertion exact",JSON.parse(currentFiles["CURRENT_IDENTITY_CONTINUITY.json"]).actual_recovery_agent_number===797);
 ck("history actual221516 receipt unmodified",currentFiles["reference/actual221/LEAN_VERIFICATION.redacted.json"]===oldFiles["reference/actual221/LEAN_VERIFICATION.redacted.json"]);
 ck("no operative ACTIVATION",!("ACTIVATION.json" in currentFiles));
 return {schema:"p196-sole226-identity797-current-author-bindings-v1",status:out.every(x=>x.pass)?"PASS_NARROW_GUARD_AND_HASH_BINDINGS":"FAILED_CURRENT_BINDINGS",checks:out,count:out.length,failed:out.filter(x=>!x.pass),original231_author_comparisons_reused_not_rerun:true,new_native:0,new_controller:0,new_helper:0,new_provider:0,new_probe:0,old_suites_rerun:0,ref_mutations:0};
}