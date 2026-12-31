function validateBindingFailureAndOneNameCorrection(I,U){
 const checks=[];const check=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
 const same=(name,a,b)=>check(name,U.eq(a,b));
 function body(key){const b=I.bodies[key];check(key+" full identity",!!b&&U.bytes(b.raw)===b.pin.bytes&&U.git(b.raw)===b.pin.blob&&U.sha256(b.raw)===b.pin.sha256);return b.raw;}
 const run=JSON.parse(body("run")),jobs=JSON.parse(body("jobs")),ref=JSON.parse(body("ref")),artifacts=JSON.parse(body("artifacts")),log=body("joblog");
 const M=JSON.parse(body("manifest")),old=body("old_workflow"),current=body("current_workflow"),inv=JSON.parse(body("inverse"));
 const source=I.activation.source_commit;
 check("original push identity",run.id===52909020696&&run.head_sha===source&&run.head_commit.id===source&&run.head_commit.tree_id===I.activation.source_tree&&run.event==="push"&&run.run_attempt===1&&run.run_number===30&&run.workflow_id===473976872);
 check("terminal observed run",run.status==="completed"&&run.conclusion==="failure"&&run.previous_attempt_url===null);
 check("one original job",jobs.total_count===1&&jobs.jobs.length===1);
 const job=jobs.jobs[0];check("original job identity",job.id===163801713466&&job.run_id===run.id&&job.head_sha===source&&job.run_attempt===1&&job.status==="completed"&&job.conclusion==="failure");
 const steps=new Map(job.steps.map(s=>[s.name,s]));const step=(name,outcome)=>{const s=steps.get(name);check("actual step "+name,!!s&&s.status==="completed"&&s.conclusion===outcome);return s;};
 const checkout=step("Check out the exact finite candidate","success");
 const binding=step("Bind controller inputs before executing them","failure");
 for(const name of ["Fetch the exact checkpoint comparison base","Validate nine selected source contracts and the unchanged active source tree","Restore exact153 minimal originals from one published original archive","Install the pinned official Lean 4.19 release","Build the official checker at the pinned commit","Compile replay and audit19 endpoints from nine selected M1 modules","Preserve actual sources objects receipts and diagnostics","Publish actual evidence on the same finite branch"])step(name,"skipped");
 step("Record actual job outcomes","success");step("Upload evidence after every outcome","success");
 check("checkout four seconds observed",Date.parse(checkout.completed_at)-Date.parse(checkout.started_at)===4000);
 check("binding after checkout",Date.parse(binding.started_at)>=Date.parse(checkout.completed_at));
 check("no native invocation log",log.includes("GATE_OUTCOME: skipped")&&log.includes("INTAKE_OUTCOME: skipped")&&log.includes("TOOLCHAIN_OUTCOME: skipped")&&log.includes("CHECKER_OUTCOME: skipped")&&log.includes("COLLECT_OUTCOME: skipped")&&log.includes("PERSIST_OUTCOME: skipped"));
 check("exact original missing filename",log.includes("FileNotFoundError: [Errno 2] No such file or directory: '/home/runner/work/p196-algorithm/p196-algorithm/research/checkpoints/serotine94-ten-seventeen-six-20261224/gate-c432-m1-nine/restore_original171.py'"));
 check("actual original AST list",old.includes('for name in ("run_gate.py","persist.py","restore_original171.py","check_sparse_inventory.py"):')&&log.includes('for name in ("run_gate.py","persist.py","restore_original171.py","check_sparse_inventory.py"):'));
 check("one measured correction",inv.sequential_edits.length===1);
 const e=inv.sequential_edits[0];check("exact replacement",e.before==='"restore_original171.py"'&&e.after==='"restore_original153.py"');
 check("whole forward",old.slice(e.start,e.start+e.before.length)===e.before&&old.slice(0,e.start)+e.after+old.slice(e.start+e.before.length)===current);
 check("whole inverse",current.slice(e.start,e.start+e.after.length)===e.after&&current.slice(0,e.start)+e.before+current.slice(e.start+e.after.length)===old);
 check("current AST filename",current.includes('for name in ("run_gate.py","persist.py","restore_original153.py","check_sparse_inventory.py"):')&&!current.includes("restore_original171.py"));
 same("retained manifest",inv.manifest,I.bodies.manifest.pin);
 check("manifest exact selected helper",M.files.some(p=>U.eq(p,inv.selected_helper))&&inv.selected_helper.path.endsWith("/restore_original153.py"));
 check("all nine source slots unchanged",M.targets.length===9&&M.targets.every((t,i)=>U.eq(t,I.targets[i])));
 check("scope nineteen endpoints",M.targets.reduce((n,t)=>n+t.endpoints.length,0)===19);
 check("scope full131",M.targets.reduce((n,t)=>n+t.full_explicit_inputs,0)===131);
 const observed=ref.object;check("original source ref after terminal",ref.ref==="refs/heads/ci/serotine94-c382-future-sixth-native"&&observed.sha===source&&observed.type==="commit");
 check("artifact metadata exact single",artifacts.total_count===1&&artifacts.artifacts.length===1);
 const art=artifacts.artifacts[0];check("original outcome-only artifact",art.id===18307165610&&art.workflow_run.id===run.id&&art.workflow_run.head_sha===source&&art.size_in_bytes===451&&art.digest==="sha256:4bfc8be6bda8fd9401f3dff3a014a7006a11e4e385f87dcd77b5b24473621d4e");
 check("single upload file observed",log.includes("With the provided path, there will be 1 file uploaded")&&log.includes("Artifact ID 18307165610"));
 same("actual prepared one modification",I.diff.counts,{ADD:0,MOD:1,DEL:0});
 check("prepared workflow only",I.diff.changes.length===1&&I.diff.changes[0].path===I.bodies.current_workflow.pin.path&&I.diff.changes[0].old.sha===I.bodies.old_workflow.pin.blob&&I.diff.changes[0].new.sha===I.bodies.current_workflow.pin.blob);
 for(const p of [I.bodies.current_workflow.pin,inv.selected_helper,inv.manifest,inv.runner,inv.publisher]){const r=I.readback[p.path];check("actual prepared path "+p.path,!!r&&r.type==="blob"&&r.sha===p.blob&&r.size===p.bytes);}
 const executable={runner:body("runner"),publisher:body("publisher"),guard:body("guard"),workflow:current};
 for(const[k,s]of Object.entries(executable)){check(k+" no historical parent execution assertion",!s.includes("expected_preceding_workflow")&&!s.includes("publication_parent")&&!s.includes("HEAD^")&&!s.includes("HEAD~"));}
 check("runner dynamic source",executable.runner.includes('["git","rev-parse","HEAD"]')&&executable.runner.includes("==SOURCE_COMMIT")&&executable.runner.includes('MANIFEST["base_commit"]'));
 check("publisher dynamic source and parent",executable.publisher.includes('git(["rev-parse","HEAD"])==SOURCE')&&executable.publisher.includes('split()==[published,SOURCE]'));
 const outcomes=M.targets.map(t=>({module:t.module,source:t.source,audit:t.audit,status:"UNINVOKED_PRE_BINDING_FAILURE",compile_processes:0,official_replay_processes:0,imported_audit_processes:0,original_job_id:job.id,reason:"The binding step failed before intake/toolchain/checker/gate; the whole gate step was skipped."}));
 return {schema:"R94_C433_ORIGINAL_BINDING_FAILURE_RECOVERY_V1",status:"ACTUAL_PRE_BINDING_FAILURE_PRESERVED",original:{source_commit:source,source_tree:I.activation.source_tree,run_id:run.id,attempt:run.run_attempt,job_id:job.id,conclusion:run.conclusion,checkout_started_at:checkout.started_at,checkout_completed_at:checkout.completed_at,checkout_elapsed_ms:4000},failure:{stage:"BIND_CONTROLLER_INPUTS",class:"FileNotFoundError",missing:"restore_original171.py",selected_existing_helper:"restore_original153.py"},outcomes,counts:{accepted:0,compile_failed_sources:0,source_invocations:0,uninvoked_sources:9,restored_original_providers:0,new_original_providers:0},prior_original199_authority_unchanged:I.original199_authority,current_proof_custody_projection_created:false,publisher:{outcome:"skipped",new_evidence_commit:false,observed_ref:source,lease_clear:true},artifact_metadata:art,artifact_payload_acquired:false,job_outcomes_json_raw_acquired:false,qualification:"The uploaded outcome-only artifact is retained by exact original API metadata and log. Its ZIP/raw contained file is not acquired or reconstructed. No source-level Lean error or acceptance is inferred. The global199 authority and all source/audit selections remain unchanged. The original consumed workflow/run remain immutable; the corrected workflow is preparation only.",checks,check_count:checks.length,all_passed:checks.every(c=>c.pass),old_validator_evaluations:0,source_proof_reexecutions:0};
}