function validateNative640(ctx,H){
 const {plan,files,projection:p,records,run,jobs,artifact,priorCore,priorCoreText,log,logId,failLog,failId}=ctx;
 const checks=[];const ck=(name,pass,evidence)=>checks.push({name,pass:!!pass,...(evidence===undefined?{}:{evidence})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
 const same=(a,b)=>eq(canonical(a),canonical(b));
 const hash=s=>({bytes:H.bytesOf(s).length,sha256:H.sha256(s),git_blob:H.gitBlob(s)});
 const job={GITHUB_REF_NAME:"ci/ffba-even-opening-repair640-20261223",GITHUB_RUN_ATTEMPT:"1",GITHUB_RUN_ID:"52065174363",GITHUB_SHA:"1a27fa7da6fbe3853f82cd62211394c3529b2f33"};
 const pre=records.find(x=>x.value.schema==="p196-native640-static-resource-preflight/v1").value;
 const prov=records.find(x=>x.value.schema==="p196-original639-selected321-byte-copy-receipt/v1").value;
 const rt=records.find(x=>x.value.schema==="p196-native640-runtime-restoration/v1").value;
 ck("one_exact_terminal_original_run",run.id===52065174363&&run.head_sha===job.GITHUB_SHA&&run.head_branch===job.GITHUB_REF_NAME&&run.run_attempt===1&&run.event==="push"&&run.status==="completed"&&run.conclusion==="failure"&&run.workflow_id===469956511);
 const actualJobs=jobs.jobs;ck("single_terminal_job_and_successful_evidence_upload",actualJobs.length===1&&actualJobs[0].id===160987018538&&actualJobs[0].conclusion==="failure"&&actualJobs[0].steps.some(x=>/upload|preserve/i.test(x.name)&&x.conclusion==="success"),actualJobs.map(x=>({id:x.id,steps:x.steps.map(y=>({name:y.name,conclusion:y.conclusion}))})));
 ck("full_console_exact_utf8_custody",same(hash(log),logId));
 ck("current_core655_exact",priorCore.accepted_count===655&&priorCore.pairs.length===655&&H.sha256(priorCoreText)===plan.authority.core_sha256);
 ck("frozen_plan_identity",H.sha256(files["target_plan.json"])===p.plan_sha256&&p.plan_sha256==="7bb70e17ef02183124927e3aa0da8066df19d28c77052601ab670b6828d7a4d6");
 ck("core_closure_catalog_exact",p.core_sha256===plan.authority.core_sha256&&p.closure_sha256===plan.authority.closure_sha256&&H.sha256(files["provider_catalog.json"])===p.provider_catalog_sha256);
 ck("prefix_only_original_result",p.completed_targets.length===12&&p.builder_call_attempts===13&&eq(p.builder_targets,plan.targets.slice(0,13).map(x=>x.module))&&p.active_target.position===13&&p.status==="FAILED_OR_INCOMPLETE_BATCH_PREFIX_EVIDENCE_RETAINED");
 ck("no_automatic_catalog_append_or_retry",p.accepted_catalog_unchanged===655&&p.automatic_catalog_append===false&&p.root_intake_pending===true&&p.active_target.automatic_retry===false);
 ck("all_inputs_and_verified_prefix_retained",p.all321_and38_sources_tools_and_verified_prefix_unchanged===true&&p.all321_provider_pairs_runtime_zip_and_receipts_unchanged===true);
 ck("same_tools_before_after",same(p.tools_before,p.tools_after)&&p.tools_before.lean.sha256===plan.runtime.lean_sha256&&p.tools_before.checker.sha256===plan.runtime.checker_sha256);
 ck("preflight_static_only",pre.status==="PASS_STATIC_INPUTS_AST_AND_REAL_RESOURCES"&&pre.python_ast_only===true&&pre.compiler_calls===0&&pre.checker_calls===0&&pre.project_imports===0&&pre.payload_calls===0);
 ck("preflight_real_resources",pre.memory.mem_available>=plan.resources.pre_install_memory_available_bytes&&pre.tmpfs_free>=plan.resources.pre_install_tmpfs_free_bytes&&pre.disk_free>=plan.resources.pre_install_disk_free_bytes);
 for(const [k,v] of Object.entries(plan.providers[0].receipt_expected))ck("provider_expected_"+k,same(prov[k],v));
 for(const k of plan.providers[0].zero_counters)ck("provider_zero_"+k,prov[k]===0);
 ck("provider_and_runtime_same_job",same(prov.new_job,job)&&same(rt.new_job,job));
 ck("runtime_restoration_only",rt.status==="PASS_EXISTING_RUNTIME_RESTORED_WITHOUT_TOOL_EXECUTION"&&rt.accepted_catalog_unchanged===655&&rt.automatic_retry===false&&rt.installer_python_attempts===1&&rt.installer_python_exit_code===0);
 for(const k of ["acceptance_assessments","accepted_object_reads","accepted_rebuilds","accepted_replays","checker_calls","compiler_calls","download_attempts","runtime_builds"])ck("runtime_zero_"+k,rt[k]===0);
 ck("runtime_exact_archive_and_tools",rt.zip_bytes===plan.runtime.zip_bytes&&rt.zip_sha256===plan.runtime.zip_sha256&&rt.lean.sha256===plan.runtime.lean_sha256&&rt.checker.sha256===plan.runtime.checker_sha256&&rt.installer_sha256===plan.runtime.installer_sha256&&rt.transport_artifact_id===plan.runtime.transport.transport_artifact_id&&rt.transport_artifact_sha256===plan.runtime.transport.transport_zip_sha256);
 ck("guard_constants_preserved",same(plan.resources,{rlimit_as_bytes:8589934592,rlimit_cpu_seconds:1200,subprocess_wall_timeout_seconds:1200,lean_threads:1,lean_flag:"-j1",cpu_affinity_slots:1,max_heartbeats:4000000,pre_install_memory_available_bytes:10956193341,pre_install_tmpfs_free_bytes:1896496701,pre_install_disk_free_bytes:2147483648,pre_build_memory_available_bytes:8858370048,guards_changed:false}));
 ck("artifact_exact_run_head_unexpired",artifact.id===17957729184&&artifact.size_in_bytes===1065866479&&artifact.digest==="sha256:9400332fb24cf709c378a609efc9f041fbe07c0d30e0adb0f119ef8919b5df4d"&&artifact.expired===false&&artifact.workflow_run.id===run.id&&artifact.workflow_run.head_sha===run.head_sha);
 const receipts=[],newPairs=[],prefixSummary=[];
 for(let i=0;i<13;i++){
   const t=plan.targets[i],q=i<12?p.completed_targets[i]:p.active_target,b=q.original_builder_result,src=files[t.source_file],prefix=t.module+":";
   ck(prefix+"source_exact",H.sha256(src)===t.source_sha256&&H.gitBlob(src)===t.source_git_blob&&H.bytesOf(src).length===t.source_bytes&&q.source_sha256===t.source_sha256&&b.source_sha256===t.source_sha256);
   ck(prefix+"exact_source_and_job",q.module===t.module&&q.position===i+1&&q.selected_accepted_pairs===321&&q.accepted_catalog_unchanged===655&&q.automatic_retry===false&&same(q.new_job,job)&&b.module===t.module&&b.source_unchanged===true);
   const root="/home/runner/work/_temp/p196_native640_even_opening_remaining/lean";
   const source=root+"/"+t.module.replaceAll(".","/")+".lean",object=source.slice(0,-5)+".olean";
   ck(prefix+"source_snapshot_and_tools",b.source===source&&b.source_snapshot===root+"/verification/"+t.module.replaceAll(".","_")+"/"+b.started_utc+"/source.lean"&&b.lean_sha256===plan.runtime.lean_sha256&&b.checker_sha256===plan.runtime.checker_sha256);
   ck(prefix+"compile_command_exact",eq(b.steps[0].command,[plan.runtime.lean,"-j1","-o",object,source]));
   ck(prefix+"pre_build_memory",q.memory_available_before_build>=plan.resources.pre_build_memory_available_bytes);
   ck(prefix+"exact_requested_audits",eq(q.expected_audits,t.expected_audits)&&new Set(t.expected_audits).size===t.expected_audits.length);
   ck(prefix+"verified_predecessor_objects_exact",same(q.new_predecessor_objects,p.completed_targets.slice(0,i).map(z=>({module:z.module,object_bytes:z.object_bytes,object_path:z.object_path,object_sha256:z.object_sha256}))));
   for(const st of b.steps){
    const originalRecord=records.find(x=>x.value.module===t.module&&x.value.name===st.name)?.value;
    const {module,...observed}=originalRecord||{};
    ck(prefix+"emitted_"+st.name+"_record_exact",module===t.module&&same(observed,st)&&st.log===b.source_snapshot.replace("source.lean",st.name+".log"));
   }
   if(i<12){
     ck(prefix+"strict_consumer_pass",q.status==="PASS_NEW_TARGET_ORIGINAL_ROOT_INTAKE_PENDING"&&q.accepted_inputs_sources_tools_predecessors_unchanged===true&&b.passed===true&&b.axiom_audit_passed===true);
     ck(prefix+"same_object_compile_and_kernel_pass",eq(b.steps.map(x=>x.name),["compile","official_kernel_replay"])&&b.steps.every(x=>x.exit_code===0&&Number.isInteger(x.exit_code))&&eq(b.steps[1].command,[plan.runtime.checker,t.module])&&q.object_path===object&&q.object_sha256===b.olean_sha256&&q.object_bytes>0);
     ck(prefix+"axioms_exact_and_allowed",same(b.axioms,q.axioms)&&eq(Object.keys(q.axioms).sort(),[...t.expected_audits].sort())&&Object.values(q.axioms).every(as=>as.every(a=>["propext","Classical.choice","Quot.sound"].includes(a))));
     const pass=records.find(x=>x.value.module===t.module&&x.value.passed===true)?.value;
     ck(prefix+"emitted_pass_audits_exact",pass&&pass.receipt===q.original_builder_receipt.path&&same(pass.axioms,q.axioms));
     ck(prefix+"not_previously_accepted",!priorCore.pairs.some(x=>x.module===t.module));
     newPairs.push({imports:t.direct_imports,module:t.module,object_sha256:q.object_sha256,source_sha256:q.source_sha256});
     prefixSummary.push({ordinal:656+i,position:i+1,module:t.module,source_sha256:t.source_sha256,source_bytes:t.source_bytes,object_sha256:q.object_sha256,object_bytes:q.object_bytes,audits:t.expected_audits,bodies:t.theorem_body_count,receipt_sha256:q.original_builder_receipt.sha256,compile_seconds:b.steps[0].seconds,checker_seconds:b.steps[1].seconds});
   }else{
     ck(prefix+"failure_not_accepted",b.passed===false&&b.steps.length===1&&b.steps[0].exit_code===1&&!b.olean_sha256&&q.status==="FAILED_OR_INCOMPLETE_ORIGINAL_EVIDENCE_RETAINED");
     ck(prefix+"failure_log_exact",same(hash(failLog),failId)&&H.sha256(failLog)===b.steps[0].log_sha256);
     ck(prefix+"deterministic_heartbeat_failure",failLog.includes(":76:50: error: (deterministic) timeout at \u0060whnf\u0060")&&failLog.includes(":117:34: error: (deterministic) timeout at \u0060whnf\u0060")&&failLog.includes("heartbeats (4000000)")&&b.steps[0].seconds<1200);
   }
   const ordered={};for(const k of ["module","source","source_sha256","source_snapshot","started_utc","lean_sha256","checker_sha256"])ordered[k]=b[k];
   ordered.steps=b.steps.map(st=>Object.fromEntries(["name","command","exit_code","seconds","maxrss_kib","log","log_sha256"].map(k=>[k,st[k]])));ordered.passed=b.passed;ordered.source_unchanged=b.source_unchanged;
   if(b.olean_sha256)ordered.olean_sha256=b.olean_sha256;
   if(b.axioms){ordered.axioms=records.find(x=>x.value.module===t.module&&x.value.passed===true).value.axioms;ordered.axiom_audit_passed=b.axiom_audit_passed;}
   const text=JSON.stringify(ordered,null,2)+"\n";const id=hash(text);
   ck(prefix+"complete_original_builder_receipt_hash_match",id.sha256===q.original_builder_receipt.sha256);
   receipts.push({position:i+1,module:t.module,text,...id});
 }
 ck("new_pair_unique",new Set(newPairs.map(x=>x.module)).size===12);
 return {checks,newPairs,prefixSummary,receipts,provider:prov,runtime:rt,preflight:pre};
}
