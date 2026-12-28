(function VerifySeventhEvidenceOrderRepair(input,texts,H,G,P){
 const checks=[],clone=x=>JSON.parse(JSON.stringify(x)),json=x=>JSON.stringify(x,null,2)+"\n",same=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),project=x=>({path:x.path,sha256:x.sha256,bytes:x.bytes});
 function check(id,pass,detail){checks.push({id,pass:pass===true,...(detail===undefined?{}:{detail})});}
 function body(role){const pin=input.roles[role],text=texts[pin.git_blob];if(typeof text!=="string")throw Error("Missing complete body: "+role);check("identity:"+role,same(G.textPin(text),pin));return text;}
 const bt=body("baseline_proof_plan"),ct=body("failed_proof_plan"),rt=body("repaired_proof_plan"),dt=body("failed_driver"),ot=body("failed_outer");
 const baseline=JSON.parse(bt),current=JSON.parse(ct),repair=JSON.parse(rt),outer=JSON.parse(ot),stage=outer.staging;
 const baseOuter=JSON.parse(body("baseline_outer")),admission=JSON.parse(body("baseline_actual_admission")),inverse=JSON.parse(body("plan_inverse"));
 const failedGenerator=body("failed_generator"),repairedGenerator=body("repaired_generator"),generatorInverse=JSON.parse(body("generator_inverse"));
 const oldEvidence=baseline.evidence.slice(0,465),oldSupport=baseline.support_files.slice(0,21);
 const extra=[...stage.evidence_copies,...stage.actual_metadata].map(project),controls=stage.source_control_bindings.map(project);
 const baselineExtra=[...baseOuter.staging.evidence_copies,...baseOuter.staging.actual_metadata].map(project);
 const baselineControls=baseOuter.staging.source_control_bindings.map(project);
 check("executed-baseline-actual-plan-authority",same(admission.source_plan,input.roles.baseline_proof_plan)&&same(admission.actual_source.plan,input.roles.baseline_proof_plan)&&admission.status==="ACTUAL_SOURCE_FREEZE_ADMITTED_UNCOMPILED_READY_FOR_NATIVE_CONTROLS");
 check("original-plan-digest-and-size-identical",baseOuter.source.proof_plan_sha256===outer.source.proof_plan_sha256&&outer.source.proof_plan_sha256===input.original_source_plan.sha256&&baseOuter.source.proof_plan_bytes===outer.source.proof_plan_bytes&&outer.source.proof_plan_bytes===277829);
 check("baseline-preservation-shape",baseline.evidence.length===482&&baseline.support_files.length===30&&baselineExtra.length===17&&baselineControls.length===9);
 check("baseline-ordered-extra-contract",same(baseline.evidence,[...oldEvidence,...baselineExtra])&&same(baseline.support_files,[...oldSupport,...baselineControls]));
 check("current-exact-counts",current.evidence.length===484&&current.support_files.length===30&&extra.length===19&&stage.evidence_copies.length===16&&stage.actual_metadata.length===3&&controls.length===9);
 for(let i=0;i<465;i++)check("original-evidence:"+i,same(current.evidence[i],oldEvidence[i])&&same(repair.evidence[i],oldEvidence[i]));
 for(let i=0;i<21;i++)check("original-support:"+i,same(current.support_files[i],oldSupport[i])&&same(repair.support_files[i],oldSupport[i]));
 for(let i=0;i<9;i++)check("current-support:"+i,same(current.support_files[21+i],controls[i])&&same(repair.support_files[21+i],controls[i]));
 const guard=x=>same(x.evidence,[...oldEvidence,...extra])&&same(x.support_files,[...oldSupport,...controls]);
 check("failed-plan-rejected-by-original-exact-order-predicate",guard(current)===false);
 check("repair-satisfies-original-exact-order-predicate",guard(repair)===true);
 const difference=[];for(let i=0;i<current.evidence.length;i++)if(!same(current.evidence[i],repair.evidence[i]))difference.push(i);
 check("exact-five-position-permutation",same(difference,[479,480,481,482,483])&&same(repair.evidence.slice(479),[482,483,479,480,481].map(i=>current.evidence[i])));
 const sorted=xs=>xs.map(x=>JSON.stringify(H.canon(x))).sort();
 check("all484-evidence-records-identical-as-multiset",same(sorted(current.evidence),sorted(repair.evidence)));
 const rest=clone(repair);rest.evidence=current.evidence;
 check("every-other-proof-plan-byte-preserved",json(rest)===ct&&ct.length===rt.length);
 for(let i=0;i<19;i++)check("repaired-ordered-extra:"+i,same(repair.evidence[465+i],extra[i]));
 const reconstructed=clone(current);reconstructed.evidence.splice(479,5,...inverse.after_tail);
 const reversed=clone(repair);reversed.evidence.splice(479,5,...inverse.before_tail);
 check("complete-plan-forward-inverse",json(reconstructed)===rt&&json(reversed)===ct&&same(inverse.before,input.roles.failed_proof_plan)&&same(inverse.after,input.roles.repaired_proof_plan));
 check("preservation-guard-body-retained",dt.includes('new["evidence"] == old["evidence"] + extra')&&dt.includes('new["support_files"] == old["support_files"] + controls')&&dt.includes('Original465 evidence or original21 support dictionaries changed'));
 const malformed=clone(repair);[malformed.evidence[479],malformed.evidence[480]]=[malformed.evidence[480],malformed.evidence[479]];
 check("same-records-wrong-order-still-rejected",!guard(malformed));
 const changed=clone(repair);changed.evidence[479].bytes+=1;check("changed-record-still-rejected",!guard(changed));
 const removed=clone(repair);removed.evidence.splice(479,1);check("missing-record-still-rejected",!guard(removed));
 const gi=generatorInverse.changes[0];
 check("one-generator-region-complete-inverse",generatorInverse.changes.length===1&&failedGenerator.split(gi.before).length===2&&failedGenerator.replace(gi.before,gi.after)===repairedGenerator&&repairedGenerator.replace(gi.after,gi.before)===failedGenerator);
 const config=JSON.parse(body("configuration"));
 const b={driver:body("baseline_driver"),workflow:body("baseline_workflow"),outer:baseOuter,static:JSON.parse(body("baseline_static")),proof_plan:baseline,descriptor:JSON.parse(body("baseline_descriptor"))};
 const reproduced=eval(failedGenerator)(b,config,H,G,P),corrected=eval(repairedGenerator)(b,config,H,G,P);
 for(const role of ["driver","workflow","outer","static","proof_plan","descriptor"]){const expected=input.roles["failed_"+role];const before=typeof reproduced[role]==="string"?reproduced[role]:json(reproduced[role]);check("failed-derivation-reproduces:"+role,same(G.textPin(before),expected));}
 check("corrected-derivation-yields-exact-order-only-plan",json(corrected.proof_plan)===rt);
 check("descriptor-and-source-binding-byte-exact",json(corrected.descriptor)===json(reproduced.descriptor)&&same(corrected.proof_plan.modules,current.modules)&&same(corrected.proof_plan.target_order,current.target_order)&&same(corrected.proof_plan.native_input,current.native_input));
 check("all105-required-names-exact",same(corrected.outer.staging.required_project_dependency_names,stage.required_project_dependency_names)&&stage.required_project_dependency_count===105);
 check("runtime-limits-and-helpers-exact",same(corrected.outer.limits,outer.limits)&&same(corrected.outer.helpers,outer.helpers)&&same(corrected.outer.accepted_input,outer.accepted_input)&&same(corrected.outer.original_intake,outer.original_intake));
 function functions(text){const starts=[...text.matchAll(/^def [A-Za-z_][A-Za-z0-9_]*\(/gm)].map(m=>m.index);return starts.map((a,i)=>text.slice(a,starts[i+1]===undefined?text.length:starts[i+1]));}
 const beforeFunctions=functions(dt),afterFunctions=functions(corrected.driver);
 check("42-complete-runtime-functions-preserved",beforeFunctions.length===42&&same(beforeFunctions,afterFunctions));
 check("unchanged-driver-size",dt.length===corrected.driver.length);
 const correctedWorkflow=body("failed_workflow").replace(input.roles.failed_driver.sha256,corrected.pins.driver.sha256).replace(input.roles.failed_outer.sha256,corrected.pins.outer.sha256);
 check("workflow-two-digest-only-derivation",correctedWorkflow===corrected.workflow);
 const required=JSON.parse(body("required105")),map=JSON.parse(body("actual_map"));
 check("actual-input625-and-required105-counts",Object.keys(map).length===625&&Object.keys(required.records).length===105);
 for(const [name,record]of Object.entries(required.records))check("accepted-record:"+name,same(map[name],record));
 const failures=checks.filter(x=>!x.pass);
 return {schema:"p196.e8.seventh-source02-evidence-order-repair-checks.v1",status:failures.length?"FAIL":"PASS_SOURCE_ONLY_ORDER_REPAIR",check_count:checks.length,passed:checks.length-failures.length,failed:failures.length,failures,checks,repaired_control_pins:corrected.pins,qualification:input.original_source_plan,source_changes:0,accepted_proof_replay:0,compiler_calls:0,original_requests:0,ref_actions:0,runtime_actions:0};
})