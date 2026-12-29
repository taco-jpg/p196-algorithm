function reviewInstructionCorrection(F3,Fix,H){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),p=H.fingerprint;
 const oldt=F3["candidate/240diag1/ACTIVATION.TEMPLATE.json"],oldtJ=JSON.parse(oldt),nt=Fix["ACTIVATION.TEMPLATE.json"],ntJ=JSON.parse(nt),oldi=F3["candidate/240diag1/INPUT_BINDINGS.json"],oi=JSON.parse(oldi),ni=Fix["INPUT_BINDINGS.json"],niJ=JSON.parse(ni),corr=JSON.parse(Fix["FENCE3_INSTRUCTION_CORRECTION.json"]);
 const old="reclaimed797 fence2 diagnostic task",now="reclaimed797 fence3 diagnostic task";
 ck("finding retained exact",corr.finding_git_blob_sha1==="2c406cbe4f5fba8fa7f4890017255d9a5aca3f71");
 ck("exactf3 preimage publication",corr.preimage_commit==="c93daf17efa855271e86b63bf321e87ea98d0dfd");
 ck("unique active instruction replacement",oldt.split(old).length===2&&nt.split(now).length===2);
 ck("whole template forward",oldt.replace(old,now)===nt);
 ck("whole template inverse",nt.replace(now,old)===oldt);
 const ifw=JSON.parse(oldi);ifw.pins.activation_template=p(nt);
 ck("only template pin changed in input forward",JSON.stringify(ifw,null,2)+"\n"===ni);
 const iiv=JSON.parse(ni);iiv.pins.activation_template=p(oldt);
 ck("complete input inverse",JSON.stringify(iiv,null,2)+"\n"===oldi);
 ck("current template whole pin",eq(p(nt),corr.updated_pins["ACTIVATION.TEMPLATE.json"]));
 ck("current input whole pin",eq(p(ni),corr.updated_pins["INPUT_BINDINGS.json"]));
 ck("current runner unchanged",eq(p(F3["candidate/240diag1/HOSTED_RUNNER.py"]),corr.updated_pins["HOSTED_RUNNER.py"]));
 ck("current workflow unchanged",eq(p(F3["candidate/240diag1/HOSTED_WORKFLOW.yml.txt"]),corr.updated_pins["HOSTED_WORKFLOW.yml.txt"]));
 ck("active text and required fields allfence3",ntJ.required_fence===3&&niJ.authority.required_fence===3&&ntJ.activation_instructions.includes(now)&&!ntJ.activation_instructions.includes(old));
 ck("template and input fresh authority disabled",ntJ.enabled===false&&ntJ.task===null&&ntJ.current_control_review_pin===null&&niJ.authority.actual_task===null&&niJ.authority.current_independent_peer===null);
 ck("actual797 owner guard unchanged",niJ.authority.required_agent_number===797&&niJ.authority.required_owner==="bowen");
 ck("historical accounting exact",eq(niJ.accounting,oi.accounting)&&eq(ntJ.prior_accounting,oldtJ.prior_accounting));
 ck("current three input pins joined",eq(niJ.pins.runner,p(F3["candidate/240diag1/HOSTED_RUNNER.py"]))&&eq(niJ.pins.workflow,p(F3["candidate/240diag1/HOSTED_WORKFLOW.yml.txt"]))&&eq(niJ.pins.activation_template,p(nt)));
 ck("new activity is metadata only",corr.native_invocations===0);
 ck("fresh operative ledger remainsnull",niJ.authority.operative_ledger===null&&ntJ.prior_accounting===null);
 return{schema:"p196-audit-http429-fence3-active-instruction-focused-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FINDING",count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,retained_transport:130,retained_other_fence3:29,old_suites_rerun:0,candidate_native_executions:0};
}
