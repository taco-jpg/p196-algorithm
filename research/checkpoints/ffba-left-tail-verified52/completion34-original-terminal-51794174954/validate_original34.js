function validateOriginal34(inp,sha){
 const checks=[],ok=(id,test)=>checks.push({id,pass:!!test});
 const {receipts,manifest,sourceDocs,priorCore,gate}=inp,pass=gate.targets.filter(t=>t.status==="PASSED"),fails=gate.targets.filter(t=>t.status==="FAILED_NOT_ACCEPTED"),blocked=gate.targets.filter(t=>t.status==="BLOCKED_MISSING_ACCEPTED_IMPORTS");
 ok("terminal_counts_2_4_21",pass.length===2&&fails.length===4&&blocked.length===21);
 ok("whole_gate_failed_individuals_preserved",gate.status==="FAILED_INDIVIDUAL_RESULTS_PRESERVED"&&gate.p196_decided===false);
 ok("requested_scope_27_57",gate.requested_new_modules.length===27&&gate.requested_endpoint_audits===57);
 ok("actual_new_counts_2_6",gate.new_objects_checked===2&&gate.endpoint_audits_checked===6);
 ok("prior_core_count_unique",priorCore.pairs.length===486&&new Set(priorCore.pairs.map(p=>p.module)).size===486);
 ok("prior_source_object_core",sha(inp.priorCoreRaw)==="90a55598bd67c0b58f3ca999c80fe07c57d49fd65eb1e6721f4c9128e0d78aee");
 ok("accepted_zero_execution",gate.accepted_dependency_compilations_in_this_gate===0&&gate.accepted_dependency_replays===0&&gate.accepted_object_pairs_unchanged===486);
 const intake=receipts["intake.json"].data,prep=receipts["prepare_status.json"].data,staticR=receipts["static_review_validation.json"].data;
 ok("intake_identity",intake.status==="EXACT486_REUSED_ZERO_PROOF_EXECUTION"&&intake.reused_pair_count===486&&intake.observed_core_sha256===sha(inp.priorCoreRaw));
 for(const k of ["accepted_source_compilations","accepted_object_replays","new_source_compilations","new_object_replays","endpoint_audits_executed"])ok("intake_zero_"+k,intake[k]===0);
 ok("intake_tools",intake.lean_sha256===inp.lean&&intake.checker_sha256===inp.checker);
 ok("intake_previous_original",intake.artifact_id===17847905705&&intake.artifact_sha256==="45f7518aaa4283cb0564c8ec9b446127b7244ef34a5687c98bfe37fa0adc3d21"&&intake.artifact_bytes===462905302);
 ok("intake_limits",intake.limits.address_space_bytes===8589934592&&intake.limits.cpu_seconds===1200&&intake.limits.wall_seconds===1200&&intake.limits.lean_threads===1);
 ok("prepare_scope",prep.new_modules===27&&prep.new_endpoints===57&&prep.exact_reused_pairs===486&&prep.accepted_to_compile===0&&prep.accepted_replays===0);
 ok("plan_cross_binding",prep.plan_sha256===gate.plan_sha256&&gate.plan_sha256==="d1094f68c3daa5d4e3ac8553a6eed5141e828ff361848e05da6790769bfaee9e");
 ok("intake_cross_binding",gate.intake_receipt_sha256===receipts["intake.json"].sha256&&prep.intake_receipt_sha256===receipts["intake.json"].sha256);
 ok("prior_gate_preserved",gate.prior_gate_receipt_sha256==="bf608b6fe7a29bcc2dba5f2fff16dd1cd83f499f527c85ad4b742dda85188d3c");
 ok("static_controller",staticR.controller_sha256===inp.runner);
 ok("static_validator",staticR.validator_sha256===inp.validator);
 ok("static_workflow",staticR.workflow_sha256===inp.workflow);
 ok("static_no_proof",staticR.proof_execution===false);
 ok("static_new_scope",staticR.new_modules===27&&staticR.endpoints===57&&staticR.accepted_pairs===486);
 for(const [path,r]of Object.entries(receipts))ok("original_frame:"+path,r.exact&&sha(r.raw)===r.sha256&&r.sha256===r.expected_sha256);
 const byModule=new Map(manifest.targets.map(t=>[t.module,t])),known=new Map(priorCore.pairs.map(p=>[p.module,p])),newPairs=[],newEndpoints=[];
 ok("exact_selected_order",JSON.stringify(manifest.targets.map(x=>x.module))===JSON.stringify(gate.requested_new_modules));
 for(const t of gate.targets){
   const m=byModule.get(t.module),src=sourceDocs[m?.source_path];
   ok("source:"+t.module,typeof src==="string"&&sha(src)===m.source_sha256&&m.source_sha256===t.source_sha256);
   ok("endpoint_scope:"+t.module,JSON.stringify(t.endpoints)===JSON.stringify(m.endpoints));
   ok("not_prior_accepted:"+t.module,!priorCore.pairs.some(p=>p.module===t.module));
   if(t.status==="BLOCKED_MISSING_ACCEPTED_IMPORTS"){ok("blocked_no_object:"+t.module,!t.object_sha256&&!t.builder_receipt);continue;}
   const path="lean/verification/"+t.builder_receipt.split("/lean/verification/")[1],r=receipts[path],b=r?.data;
   ok("builder_receipt:"+t.module,!!r&&r.sha256===t.builder_receipt_sha256&&b.module===t.module&&b.source_sha256===t.source_sha256&&b.source_unchanged===true);
   ok("builder_tools:"+t.module,b.lean_sha256===inp.lean&&b.checker_sha256===inp.checker);
   if(t.status==="FAILED_NOT_ACCEPTED"){ok("failed_no_acceptance:"+t.module,b.passed===false&&!t.object_sha256&&b.steps.some(s=>s.exit_code!==0));continue;}
   ok("pass_flags:"+t.module,b.passed===true&&b.axiom_audit_passed===true);
   ok("same_object:"+t.module,b.olean_sha256===t.object_sha256&&/^[a-f0-9]{64}$/.test(t.object_sha256));
   ok("compile_and_kernel:"+t.module,JSON.stringify(b.steps.map(s=>s.name))===JSON.stringify(["compile","official_kernel_replay"])&&b.steps.every(s=>s.exit_code===0));
   ok("exact_kernel_module:"+t.module,b.steps[1].command.at(-1)===t.module&&b.steps[1].command[0].endsWith("/lean4checker"));
   ok("strict_single_thread:"+t.module,b.steps[0].command.includes("-j1"));
   ok("imported_audit_success:"+t.module,t.imported_endpoint_audit.exit_code===0&&t.imported_endpoint_audit.error_class===null);
   ok("import_closure:"+t.module,m.imports.every(i=>known.has(i)));
   ok("no_source_holes:"+t.module,!/\b(sorry|admit|axiom|sorryAx)\b/.test(src));
   const allowed=["Classical.choice","Quot.sound","propext"];
   for(const ep of t.endpoints){
     const ax=t.imported_endpoint_axioms[ep],bx=b.axioms[ep];
     ok("axioms:"+ep,Array.isArray(ax)&&JSON.stringify([...ax].sort())===JSON.stringify(allowed)&&JSON.stringify([...bx].sort())===JSON.stringify(allowed));
     newEndpoints.push(ep);
   }
   ok("audit_exact_endpoint_names:"+t.module,JSON.stringify(Object.keys(t.imported_endpoint_axioms).sort())===JSON.stringify([...t.endpoints].sort())&&JSON.stringify(Object.keys(b.axioms).sort())===JSON.stringify([...t.endpoints].sort()));
   const pair={module:t.module,source_sha256:t.source_sha256,object_sha256:t.object_sha256,imports:m.imports};newPairs.push(pair);known.set(t.module,pair);
 }
 ok("new_pairs_exact_2_6",newPairs.length===2&&newEndpoints.length===6);
 return {schema:"ffba-original34-root-individual-acceptance-review-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks,new_pairs:newPairs,new_endpoints:newEndpoints,whole_gate_passed:false,p196_decided:false,accepted_count:488};
}
