function reproduceHeadsSource03(input,bodies,H,G) {
 const checks=[],ck=(id,pass,evidence={})=>checks.push({id,pass:!!pass,evidence}),same=(x,y)=>JSON.stringify(H.canon(x))===JSON.stringify(H.canon(y)),T={},D={};
 for(const [role,p]of Object.entries(input.roles)){const t=bodies[p.git_blob];if(typeof t!=="string")throw Error("missing "+role);T[role]=t;ck("identity."+role,same(G.textPin(t),p));try{D[role]=JSON.parse(t);}catch{D[role]=t;}}
 const meta=eval("("+T.metadata_generator+")")({config:D.config,old_outer:T.old_outer,old_plan:T.old_plan,old_static:T.old_static,old_descriptor:T.old_descriptor,current_api:T.source03_api,old_controls:input.old_controls,old_evidence:input.old_evidence},G);
 for(const role of ["descriptor","proof_plan","static"])ck("metadata.exact."+role,meta[role].text===T[role]&&same(meta[role].pin,input.roles[role]));
 const py=eval("("+T.python_literal_parser+")"),globals={};
 for(const m of T.old_driver.matchAll(/^([A-Z][A-Z_0-9]*) = ([^\n]*)$/gm)){try{globals[m[1]]=py(m[2]);}catch{}}
 const declarations=eval("("+T.extractor+")")(T.old_driver,G);
 const oldValidator=declarations.find(x=>x.name==="validate_primitive_plan"&&x.indent===0).definition;
 const output=eval("("+T.controls_generator+")")({config:D.config,metadata:meta,old_controls:input.old_controls,old_checkpoint:input.old_checkpoint,old_globals:globals,old_driver:T.old_driver,old_validator:oldValidator,current_validator:T.validator_body,old_outer:T.old_outer,old_workflow:T.old_workflow},G);
 for(const role of ["driver","outer","workflow"])ck("controls.exact."+role,output[role].text===T[role]&&same(output[role].pin,input.roles[role]));
 ck("driver.groups29",output.driver.groups.length===29);
 ck("workflow.groups9",output.workflow.groups.length===9);
 const c=D.config,b=c.executed_baseline,producer=D.source02_admission.producer,terminal=D.baseline_terminal,genuine=D.baseline_genuine;
 ck("baseline.actual.head",producer.head===b.candidate&&producer.tree===b.tree&&terminal.candidate.commit===b.candidate&&terminal.candidate.tree===b.tree);
 ck("baseline.actual.run",producer.run===b.run&&terminal.run.id===b.run&&terminal.run.head_sha===b.candidate);
 ck("baseline.actual.job",producer.job===b.job&&terminal.jobs.jobs.some(j=>j.id===b.job&&j.run_id===b.run&&j.status==="completed"&&j.conclusion==="success"));
 ck("baseline.actual.success",producer.conclusion==="success"&&producer.attempt===1&&terminal.run.status==="completed"&&terminal.run.conclusion==="success"&&terminal.run.run_attempt===1);
 ck("baseline.actual.workflow",producer.workflow===terminal.run.path&&same(producer.workflow_pin,input.roles.old_workflow));
 ck("baseline.genuine",genuine.status==="FULL_GENUINE_REVIEW_CLOSED_PASS"&&same(producer.genuine,input.roles.baseline_genuine));
 ck("baseline.authority",same(producer.terminal,input.roles.baseline_terminal)&&same(c.executed_baseline.actual_source_admission,input.roles.source02_admission));
 const reproduced=eval("("+T.static_verifier+")")(D.static_input,bodies,H,G),rt=JSON.stringify(reproduced,null,2)+"\n";
 ck("complete_static_output.exact",rt===T.static_checks,{checks:reproduced.passed,failed:reproduced.failed});
 ck("complete_static_output.pass1930",reproduced.failed===0&&reproduced.passed===1930);
 ck("no_source03_actual_freeze",c.actual_source03_freeze===null&&c.actual_native_result===null);
 const failures=checks.filter(x=>!x.pass);
 return {schema:"p196.e8.heads-source03-preparation-exact-reproduction.v1",status:failures.length?"FAIL":"PASS",passed:checks.length-failures.length,failed:failures.length,checks,failures,static_reproduced_checks:1930,source_review_reused_checks:391,source_mathematics_reproved:false,executed_baseline:{head:b.candidate,tree:b.tree,run:b.run,job:b.job,conclusion:"success"},runtime_invocations:0,original_requests:0,ref_actions:0};
}
