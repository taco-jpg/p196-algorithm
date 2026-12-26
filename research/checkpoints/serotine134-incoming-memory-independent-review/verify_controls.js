function verifyIncomingControls(I,G,U,D){
 const C=[],c=(id,ok)=>C.push({id,status:ok?"PASS":"FAIL"}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const h=t=>{const b=U.utf8encode(t),g=D.gitCreate(b.length);D.update(g,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:D.finish(g)}};
 const p=(t,q)=>{const x=h(t);return x.bytes===q.bytes&&x.sha256===q.sha256&&x.git_blob===q.git_blob};
 const fn=(t,n)=>{const a=t.indexOf("def "+n+"("),r=/^(?:def |class |if __name__)/gm;r.lastIndex=a+1;const e=r.exec(t);return t.slice(a,e?e.index:t.length).replace(/\n+$/,"\n")};
 for(const [n,t]of Object.entries({driver:I.driver,workflow:I.workflow,instrumented_source:I.instrumented,marker_manifest:I.manifestText}))c("actual_input:"+n,p(t,I.contract.inputs[n]));
 c("actual_original_source",p(I.originalSource,I.manifest.source_origin));c("actual_original_controller",p(I.originalController,I.contract.original_controller));
 c("initial_driver_pin",p(I.initialDriver,I.repair.driver.before));c("fixed_driver_pin",p(I.driver,I.repair.driver.after));
 c("initial_workflow_pin",p(I.initialWorkflow,I.repair.workflow.before));c("fixed_workflow_pin",p(I.workflow,I.repair.workflow.after));
 c("initial_parent_retired",I.initialCommit.parents.length===1&&I.initialCommit.parents[0].sha===I.retiredBase);
 c("fixed_parent_initial",I.fixedCommit.parents.length===1&&I.fixedCommit.parents[0].sha===I.initialRef);
 c("initial_six_added_paths",I.initialCompare.files.length===6&&I.initialCompare.files.every(f=>f.status==="added"&&f.filename.startsWith(I.prefix+"/")));
 const expected=["DIAGNOSTIC_SCOPE.json","REVIEW_CONTRACT.json","SIGNAL_AND_ANCESTRY_REPAIR.json","diagnose_memory.py","workflow.yml.txt"].map(n=>I.prefix+"/"+n).sort();
 c("exact_fixed_five_paths",eq(I.fixedCompare.files.map(f=>f.filename).sort(),expected)&&I.fixedCompare.too_large!==true);
 c("six_driver_patches",I.repair.driver.patches.length===6);let x=I.initialDriver;
 I.repair.driver.patches.forEach((q,i)=>{c("forward_fragment_"+i,x.slice(q.offset_utf16,q.offset_utf16+q.before.length)===q.before);x=x.slice(0,q.offset_utf16)+q.after+x.slice(q.offset_utf16+q.before.length)});c("full_driver_forward",x===I.driver);
 [...I.repair.driver.patches].reverse().forEach((q,i)=>{c("inverse_fragment_"+i,x.slice(q.offset_utf16,q.offset_utf16+q.after.length)===q.after);x=x.slice(0,q.offset_utf16)+q.before+x.slice(q.offset_utf16+q.after.length)});c("full_driver_inverse",x===I.initialDriver);
 c("sole_depth_change",I.initialWorkflow.replace("fetch-depth: 2","fetch-depth: 8")===I.workflow&&I.workflow.replace("fetch-depth: 8","fetch-depth: 2")===I.initialWorkflow);
 const op=fn(I.originalController,"prepare"),dr=fn(I.driver,"diagnostic_restore"),tr=I.contract.restoration_transform;
 c("actual_original_prepare",op===tr.before.replace(/\n+$/,"\n"));c("actual_diagnostic_restore",dr===tr.after.replace(/\n+$/,"\n"));
 c("full_restoration_two_name_inverse",op.replace("def prepare():\n    scope=preflight()","def diagnostic_restore():\n    scope=diagnostic_preflight()")===dr);
 const ns=[...I.initialDriver.matchAll(/^def (\w+)\(/gm)].map(z=>z[1]);c("seven_driver_functions",ns.length===7);
 for(const n of ns.filter(n=>n!=="diagnostic_execute"))c("unchanged_function:"+n,fn(I.initialDriver,n)===fn(I.driver,n));
 c("only_one_Popen",(I.driver.match(/subprocess\.Popen\(/g)||[]).length===1);
 c("no_original_main_prepare_execute",!/_gate\.(?:main|prepare|execute)\(/.test(I.driver));
 c("no_environment_spoof",!/os\.environ\s*\[[^\]]+\]\s*=/.test(I.driver)&&!I.driver.includes("os.environ.update("));
 const old=I.initialScope,s=I.scope,sc=JSON.parse(JSON.stringify(s));sc.inputs=old.inputs;c("scope_only_role_pin_change",eq(sc,old));
 c("four_required_roles",eq(Object.keys(s.inputs).sort(),["driver","instrumented_source","marker_manifest","workflow"].sort())&&eq(s.inputs,I.contract.inputs));
 c("source_marker_pins_unchanged",eq(s.inputs.instrumented_source,old.inputs.instrumented_source)&&eq(s.inputs.marker_manifest,old.inputs.marker_manifest));
 c("scope_unfrozen_null_approvals",s.status==="UNFROZEN"&&s.source_commit===null&&s.activation_base===null&&s.root_review===null&&s.independent_review===null);
 c("fixed_scope_limits",s.native_process_limit===1&&s.accepted_proof_reexecutions===0&&s.theorem_acceptance===false&&s.cpu_count===1&&s.memory_bytes===8589934592&&s.wall_seconds===1200);
 c("required_five_booleans",eq(I.contract.required_true,["source_bytes_preserved","native_actions_at_most_one","accepted_proof_reexecution_zero","no_theorem_acceptance","original_restoration_body_preserved"]));
 c("required_schema_status",I.contract.required_schema==="p196-incoming20-memory-diagnostic-control-review-v1"&&I.contract.required_status==="DIAGNOSTIC_CONTROL_PASS");
 c("original_failure_retained",I.contract.original_failure.retirement===I.retiredBase&&I.contract.original_failure.run_id===51876429320&&I.contract.original_failure.job_id===160385342097&&I.contract.original_failure.terminal_must_not_be_refetched===true);
 c("bounded_chain_fits_depth8",I.repair.expected_activation_ancestry.length===4&&I.repair.expected_activation_ancestry[2]===I.initialRef&&I.repair.expected_activation_ancestry[3]===I.retiredBase);
 for(const q of G){const t=q.file==="workflow"?I.workflow:q.file==="original_controller"?I.originalController:q.function?fn(I.driver,q.function):I.driver;c(q.id,q.fragments.every(z=>t.includes(z)));}
 const failed=C.filter(z=>z.status==="FAIL");return{schema:"p196-incoming20-independent-control-checks-v1",reviewed_commit:I.fixedRef,status:failed.length?"FAIL":"PASS",checks_passed:C.length-failed.length,checks_failed:failed.length,checks:C,blockers:failed,driver_execution:false,python_execution:false,native_calls:0,original_log_requests:0,original_artifact_requests:0};
}