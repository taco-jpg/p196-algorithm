function reviewFence3Successor(F,S,H){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=H.fingerprint;
 const report=JSON.parse(S["FENCE3_SUCCESSOR.json"]),n=p=>S["candidate/240diag1/"+p],o=p=>F["candidate/240diag1/"+p];
 for(const p of ["HOSTED_RUNNER.py","HOSTED_WORKFLOW.yml.txt","ACTIVATION.TEMPLATE.json","INPUT_BINDINGS.json"]){
  ck("f3 current pin "+p,eq(pin(n(p)),report.updated_pins[p]));
  ck("f3 preservedf2 pin "+p,eq(pin(o(p)),report.baseline_fence2_pins[p]));
  ck("f3 complete historical body "+p,S["history/unlaunched-fence2/240diag1/"+p]===o(p));
 }
 const oldGuard='task["taskId"] == DIAGNOSTIC_TASK_ID and task["fence"] == 2',newGuard=oldGuard.slice(0,-1)+"3";
 ck("one current guard from2to3",o("HOSTED_RUNNER.py").split(oldGuard).length===2&&n("HOSTED_RUNNER.py").split(newGuard).length===2);
 ck("whole runner forward",o("HOSTED_RUNNER.py").replace(oldGuard,newGuard)===n("HOSTED_RUNNER.py"));
 ck("whole runner inverse",n("HOSTED_RUNNER.py").replace(newGuard,oldGuard)===o("HOSTED_RUNNER.py"));
 const os=pin(o("HOSTED_RUNNER.py")).sha256,ns=pin(n("HOSTED_RUNNER.py")).sha256;
 ck("workflow exactlytwohashes",o("HOSTED_WORKFLOW.yml.txt").split(os).length===3&&n("HOSTED_WORKFLOW.yml.txt").split(ns).length===3);
 ck("whole workflow forward",o("HOSTED_WORKFLOW.yml.txt").split(os).join(ns)===n("HOSTED_WORKFLOW.yml.txt"));
 ck("whole workflow inverse",n("HOSTED_WORKFLOW.yml.txt").split(ns).join(os)===o("HOSTED_WORKFLOW.yml.txt"));
 const ot=JSON.parse(o("ACTIVATION.TEMPLATE.json")),nt=JSON.parse(n("ACTIVATION.TEMPLATE.json")),oi=JSON.parse(o("INPUT_BINDINGS.json")),ni=JSON.parse(n("INPUT_BINDINGS.json"));
 const tf=JSON.parse(o("ACTIVATION.TEMPLATE.json"));tf.approved_runner_sha256=ns;tf.approved_workflow_sha256=pin(n("HOSTED_WORKFLOW.yml.txt")).sha256;tf.required_fence=3;
 ck("template exactthreefield forward",JSON.stringify(tf,null,2)+"\n"===n("ACTIVATION.TEMPLATE.json"));
 const tr=JSON.parse(n("ACTIVATION.TEMPLATE.json"));tr.approved_runner_sha256=os;tr.approved_workflow_sha256=pin(o("HOSTED_WORKFLOW.yml.txt")).sha256;tr.required_fence=2;
 ck("template exactthreefield inverse",JSON.stringify(tr,null,2)+"\n"===o("ACTIVATION.TEMPLATE.json"));
 const inf=JSON.parse(o("INPUT_BINDINGS.json"));inf.authority.required_fence=3;for(const[k,p]of [["runner","HOSTED_RUNNER.py"],["workflow","HOSTED_WORKFLOW.yml.txt"],["activation_template","ACTIVATION.TEMPLATE.json"]])inf.pins[k]=pin(n(p));
 ck("input authority andthreepins forward",JSON.stringify(inf,null,2)+"\n"===n("INPUT_BINDINGS.json"));
 const ir=JSON.parse(n("INPUT_BINDINGS.json"));ir.authority.required_fence=2;for(const[k,p]of [["runner","HOSTED_RUNNER.py"],["workflow","HOSTED_WORKFLOW.yml.txt"],["activation_template","ACTIVATION.TEMPLATE.json"]])ir.pins[k]=pin(o(p));
 ck("input authority andthreepins inverse",JSON.stringify(ir,null,2)+"\n"===o("INPUT_BINDINGS.json"));
 ck("same Root797 task retained",report.actual_fresh_task.taskId===report.expired_unused_fence2.taskId&&report.actual_fresh_task.owner==="bowen"&&report.actual_fresh_task.agentNumber===797&&report.actual_fresh_task.fence===3&&report.actual_fresh_task.resultEventId===null);
 ck("renew rejection and old task preserved",report.renew_failure.error_code==="INVALID_ARGUMENT"&&report.expired_unused_fence2.fence===2);
 ck("current template input requiredfence3",nt.required_fence===3&&ni.authority.required_fence===3);
 ck("activation instruction matches operative fence3",nt.activation_instructions.includes("fence3 diagnostic task")&&!nt.activation_instructions.includes("fence2 diagnostic task"));
 ck("still disabled no new authority",nt.enabled===false&&nt.current_control_review_pin===null&&nt.task===null&&ni.authority.current_independent_peer===null&&ni.authority.actual_task===null&&ni.authority.operative_ledger===null);
 ck("historical accounting exact",eq(ot.prior_accounting,nt.prior_accounting)&&eq(oi.accounting,ni.accounting));
 ck("no diagnostic launch or237mutation",report.diagnostic_native_invocations===0&&report.scope237_unchanged===true&&report.operative_ledger===null);
 ck("shared transport body exact",n("HOSTED_RUNNER.py").includes(F["DOWNLOAD_METHOD.py.txt"]));
 return{schema:"p196-audit-http429-fence3-focused-review-v1",status:checks.every(x=>x.pass)?"PASS":"CONCRETE_CURRENT_METADATA_FINDING",count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,execution:{native:0,controller:0,old_suites:0,ref_mutation:0}};
}
