function verifyCase39SavedFailure(I,H) {
  const checks=[];
  const eq=(a,b)=>H.canon(a)===H.canon(b);
  const add=(name,pass)=>{if(checks.some(x=>x.name===name))throw Error("duplicate check "+name);checks.push({name,pass:!!pass});};
  const parse=JSON.parse, F=I.failure, O=I.original;
  const C=parse(O["FROZEN_ORIGINAL_CONTEXT.json"]), frozen=parse(I.context), initial=parse(I.initialContext), pins=parse(I.activePins);
  const priorContext=parse(I.priorContextReview), priorInitial=parse(I.priorInitialReview), sourceReview=parse(I.sourceReview);
  const receipt=parse(F["DECODED_PROJECTION_RECEIPT.json"]), ledger=parse(F["ORIGINAL_ACQUISITION_LEDGER.json"]);
  const originalLedger=parse(O["ORIGINAL_ACQUISITION_LEDGER.json"]), terminalRun=parse(O["TERMINAL_RUN.json"]), terminalJobs=parse(O["TERMINAL_JOBS.json"]);
  const run=parse(F[C.paths.run]), manifest=parse(F[C.paths.export_manifest]), assessment=parse(F["ORIGINAL_FAILURE_ASSESSMENT.json"]), history=parse(F["ROOT_SELECTOR_HISTORY.json"]);
  const artifacts=parse(F["ORIGINAL_ARTIFACT_METADATA_ONLY.json"]).artifacts;
  const G=I.git, fp=H.fingerprint, source=F[C.paths.source], audit=F[C.paths.audit];
  const compilePath=C.prefix+"evidence/"+C.target.module.split(".").pop()+".compile.log", log=F[compilePath], stage=run.stages[0];
  const actual={head:"ca76df91ab373b27cfb9df17a0fd5221af7f7387",run_id:52120367441,job_id:161163587129,attempt:1,workflow_id:470388990};
  const expectedErrors=[1491,1495,1510,1525,1542], goals=["carry A 13 = 0","carry A 14 = 0","carry A 15 = 0","carry A 16 = 0","carry A 17 = 1"];
  const crc32=text=>{let v=0xffffffff;for(const b of H.utf8(text)){v^=b;for(let k=0;k<8;k++)v=(v>>>1)^((v&1)?0xedb88320:0);}return((v^0xffffffff)>>>0).toString(16).padStart(8,"0");};
  add("failure_commit_identity",G.failure_commit.sha==="8da0d0c5582db7695ee3ca08f159ebed5df3b9cf");
  add("failure_sole_log_parent",eq(G.failure_commit.parents.map(p=>p.sha),["93a3d8085e37d31617af9b2a4c33bd85226a6c39"]));
  add("log_commit_identity",G.log_commit.sha==="93a3d8085e37d31617af9b2a4c33bd85226a6c39");
  add("failure_tree_complete",G.failure_tree.truncated===false);
  add("log_tree_complete",G.log_tree.truncated===false);
  const failureRows=G.failure_tree.tree.filter(x=>x.type==="blob"),logRows=G.log_tree.tree.filter(x=>x.type==="blob");
  add("eleven_failure_bodies",failureRows.length===11&&eq(Object.keys(F).sort(),failureRows.map(x=>x.path).sort()));
  add("five_log_bodies",logRows.length===5&&eq(Object.keys(O).sort(),logRows.map(x=>x.path).sort()));
  for(const [label,files,rows] of [["failure",F,failureRows],["original",O,logRows]])for(const r of rows){
    const p=fp(files[r.path]);
    add(label+"_whole_body:"+r.path,p.bytes===r.size&&p.git_blob_sha1===r.sha&&r.mode==="100644");
  }
  add("failure_packet_git_tree",H.buildGitTree(failureRows.map(r=>({path:r.path,...fp(F[r.path])})),H).sha===G.failure_tree.sha);
  add("log_packet_git_tree",H.buildGitTree(logRows.map(r=>({path:r.path,...fp(O[r.path])})),H).sha===G.log_tree.sha);
  add("whole_original_436686",fp(O["original.log"]).bytes===436686&&fp(O["original.log"]).sha256==="e0413dffd934ceafa579db8fba24de36bc33474cd7eb7556cbd5d9f4cc1d894b");
  add("original_context_log_binding",eq(C.actual.original_log_binding,fp(O["original.log"])));
  add("active_pins_binding",eq(C.actual.active_pins_binding,fp(I.activePins))&&run.pins_sha256===fp(I.activePins).sha256);
  add("prior_context_review_receipt",fp(I.priorContextReview).sha256==="ead12b2bab3b113e62366b345100356e4ee3c8b8582860cd25a7e4af398794d2");
  add("prior_initial_review_receipt",fp(I.priorInitialReview).sha256==="5c197c9508ebac9d23d1c00ec71f37b9e68640f4937a2234b537199fc86f94e4");
  const stableKeys=Object.keys(frozen).filter(k=>!["status","actual","authority","current_pending_bindings"].includes(k));
  add("actual_context_preserves_reviewed_contract",stableKeys.every(k=>eq(C[k],frozen[k])));
  const changedFromInitial=Object.keys(C).filter(k=>!eq(C[k],initial[k])).sort();
  add("terminal_context_only_status_log_pending",eq(changedFromInitial,["actual","authority","current_pending_bindings","status"]));
  add("terminal_authority_only_activation_status",Object.keys(C.authority).filter(k=>!eq(C.authority[k],initial.authority[k])).join(",")==="activation"&&Object.keys(C.authority.activation).filter(k=>!eq(C.authority.activation[k],initial.authority.activation[k])).join(",")==="status");
  add("terminal_context_preserves_initial_identity",Object.keys(actual).every(k=>C.actual[k]===initial.actual[k]&&C.actual[k]===actual[k]));
  add("terminal_context_log_only_actual_update",Object.keys(C.actual).filter(k=>!eq(C.actual[k],initial.actual[k])).join(",")==="original_log_binding");
  add("actual_scope_59_1_1_3",eq(run.scope,{accepted_inputs:59,new_modules:1,new_endpoints:1,native_stages:3}));
  add("source_graph_exact_current_context",eq(run.source_graph,C.expected_graph));
  add("source_graph_60_97_5",Object.keys(run.source_graph).length===60&&Object.values(run.source_graph).flat().filter(x=>x!=="Std").length===97&&Object.values(run.source_graph).flat().filter(x=>x==="Std").length===5);
  add("full_original_telescope_17_14_5",C.endpoint.explicit_arguments===17&&C.endpoint.proof_premises===14&&C.endpoint.conclusion_implications===5);
  add("no_additional_public_premises",Array.isArray(C.endpoint.additional_public_premises)&&C.endpoint.additional_public_premises.length===0);
  add("source_identity_current_reviewed",fp(source).bytes===108056&&fp(source).sha256===C.target.source_sha256&&fp(source).sha256==="4f01afbbb49088c0fa40beec8dce2210f2bb2ce03767446dc199e3d0a7eb914a");
  add("audit_identity_current_reviewed",fp(audit).bytes===13914&&fp(audit).sha256===C.target.audit_sha256&&fp(audit).sha256==="9bc62dc72f641381b57726c681dbbd94d5f6d07814e5d985dda587456b58f4d9");
  add("actual_source_contains_full_endpoint",source.includes(C.endpoint.full_declaration));
  add("actual_audit_contains_full_literal_type",audit.includes(C.endpoint.audit_literal_type));
  add("source_full_type_fingerprint",fp(C.endpoint.literal_type).sha256===C.endpoint.literal_type_sha256);
  add("audit_full_type_fingerprint",fp(C.endpoint.audit_literal_type).sha256===C.endpoint.audit_literal_type_sha256);
  add("saved_source_review_identity",fp(I.sourceReview).sha256==="59b8ef3ae15de780976cdb71100b6d1492ce18361717eb995513afbac86d3e79");
  add("saved_source_review_types_unchanged",sourceReview.complete_source_type===C.endpoint.literal_type&&sourceReview.complete_literal_audit_type===C.endpoint.audit_literal_type);

  add("terminal_run_exact_identity",terminalRun.id===actual.run_id&&terminalRun.head_sha===actual.head&&terminalRun.run_attempt===1&&terminalRun.workflow_id===actual.workflow_id&&terminalRun.head_branch===C.branch);
  add("terminal_run_completed_failure",terminalRun.status==="completed"&&terminalRun.conclusion==="failure");
  add("one_terminal_job",terminalJobs.total_count===1&&terminalJobs.jobs.length===1);
  const job=terminalJobs.jobs[0],steps=job.steps;
  add("terminal_job_exact_identity",job.id===actual.job_id&&job.run_id===actual.run_id&&job.head_sha===actual.head);
  add("terminal_job_completed_failure",job.status==="completed"&&job.conclusion==="failure");
  for(const n of [3,4,6,7])add("terminal_preservation_step_"+n,steps.find(s=>s.number===n)?.status==="completed"&&steps.find(s=>s.number===n)?.conclusion==="success");
  add("terminal_native_step_failed",steps.find(s=>s.number===5)?.status==="completed"&&steps.find(s=>s.number===5)?.conclusion==="failure");
  add("native_receipt_exact_head",run.source_commit===actual.head);
  add("native_receipt_failed",run.status==="failed");
  add("one_started_native_process",run.native_processes_started===1&&run.native_launch_attempts===1&&run.stages.length===1);
  add("no_completed_targets",Array.isArray(run.targets)&&run.targets.length===0);
  add("one_compile_failure_rc1",stage.stage==="compile"&&stage.module===C.target.module&&stage.status==="failed"&&stage.returncode===1);
  add("recorded_duration_not_timeout",stage.seconds===72.920291684&&stage.seconds<C.limits.wall_seconds&&stage.returncode!==124);
  const expectedCommand=[C.compiler,...C.flags,"-o","/home/runner/work/_temp/"+C.paths.object,C.target.module.replaceAll(".","/")+".lean"];
  add("actual_compile_exact_command",eq(stage.command,expectedCommand));
  add("actual_compile_exact_cwd",stage.cwd==="/home/runner/work/_temp/"+C.prefix+"lean");
  add("actual_compile_log_hash",stage.log_sha256===fp(log).sha256&&fp(log).bytes===5952&&fp(log).sha256==="e2625c00b9dfd870862880aadaa0528071f7afd45f06b7e851c9ca077c31996a");
  add("actual_receipt_failure_scope",run.failure==="Actual stage failure: "+C.target.module.split(".").pop()+".compile");
  const observedLimits={observed_child_limits:{cpu_seconds:[C.limits.cpu_seconds,C.limits.cpu_seconds],cpus:C.limits.cpus,memory_bytes:[C.limits.memory_bytes,C.limits.memory_bytes],stack_bytes:[C.limits.stack_bytes,C.limits.stack_bytes]},parent_wall_timeout_seconds:C.limits.wall_seconds,schema:"p196-case59-declaration-progress-child-limits-v1"};
  add("actual_resource_prefix_exact",log.startsWith("P196_CASE59_NATIVE_LIMITS "+H.canon(observedLimits)+"\n"));
  add("limits_unchanged_300s",eq(C.limits,{memory_bytes:8589934592,cpu_seconds:300,wall_seconds:300,cpus:1,stack_bytes:67108864}));
  const sourceMarkers=Array.from(source.matchAll(/^  h\.putStr "(P196_CASE59_DECLARATION_PROGRESS [^"\n]+)\\n"$/gm),m=>m[1]);
  const logMarkers=log.split("\n").filter(x=>x.startsWith("P196_CASE59_DECLARATION_PROGRESS "));
  add("fifty_exact_markers",sourceMarkers.length===50&&eq(logMarkers,sourceMarkers));
  add("marker_sequence_complete",sourceMarkers[49]==="P196_CASE59_DECLARATION_PROGRESS DECLARATIONS_COMPLETE 49"&&sourceMarkers.slice(0,49).every((s,i)=>s.startsWith("P196_CASE59_DECLARATION_PROGRESS BEGIN "+String(i+1).padStart(2,"0")+" ")));
  const errors=Array.from(log.matchAll(/^([^\n]+\.lean):(\d+):(\d+): error: ([^\n]+)$/gm),m=>({file:m[1],line:Number(m[2]),column:Number(m[3]),message:m[4]}));
  add("exact_five_omega_diagnostics",errors.length===5&&eq(errors.map(x=>x.line),expectedErrors)&&errors.every(e=>e.column===36&&e.message==="omega could not prove the goal:"&&e.file===C.target.module.replaceAll(".","/")+".lean"));
  const lines=source.split("\n"),start=lines.findIndex(s=>s==="private theorem grand_predecessor_nineteen_bound")+1;
  const next=lines.findIndex((s,i)=>i+1>start&&s.includes("P196_CASE59_DECLARATION_PROGRESS BEGIN 39 "))+1;
  add("private38_exact_location",start===1454&&next===1584&&sourceMarkers[37]==="P196_CASE59_DECLARATION_PROGRESS BEGIN 38 grand_predecessor_nineteen_bound");
  for(let i=0;i<errors.length;i++){
    const e=errors[i];
    add("diagnostic_inside_private38_"+e.line,e.line>start&&e.line<next);
    add("diagnostic_exact_goal_"+e.line,lines[e.line-1].includes(goals[i]+" := by omega"));
  }
  add("public_endpoint_after_five_errors",lines.findIndex(s=>s.includes("theorem "+C.target.endpoints[0].split(".").pop()))+1>next);
  add("failed_axiom_output_rejected",log.includes("'"+C.target.endpoints[0]+"' depends on axioms:")&&log.includes("sorryAx")&&stage.returncode!==0);
  add("source_has_no_sorry_admit_token",!/\b(?:sorry|admit|sorryAx)\b/.test(source));
  add("audit_has_no_sorry_admit_token",!/\b(?:sorry|admit|sorryAx)\b/.test(audit));
  add("saved_context_uncompiled_endpoint",C.endpoint.native_acceptance===null||C.endpoint.native_acceptance===false);
  add("no_replay_or_audit_stage",!run.stages.some(s=>s.stage==="official_replay"||s.stage==="imported_audit"));
  add("no_new_object_postcheck",eq(stage.postcheck.new_object_hashes,{})&&eq(run.latest_postcheck.new_object_hashes,{})&&eq(run.failure_postcheck.new_object_hashes,{}));
  add("no_old_proof_or_canonical_action",run.old_source_compilations===0&&run.old_replays===0&&run.canonical_key_updates===0&&run.canonical_activation===false&&run.version_probes===0);

  add("accepted_snapshot_exact59",run.accepted_import_count===59&&Object.keys(run.accepted_import_snapshot).length===59&&eq(run.accepted_import_snapshot,C.expected_snapshot));
  add("accepted_links_exact59",Object.keys(run.accepted_import_links).length===59&&Object.keys(C.expected_snapshot).every(p=>run.accepted_import_links[p]?.object_sha256===C.expected_snapshot[p]));
  for(const [name,p] of [["stage",stage.postcheck],["latest",run.latest_postcheck],["failure",run.failure_postcheck]]){
    add(name+"_accepted59_postcheck",p.status==="passed"&&p.accepted_import_count===59&&p.actual_link_count===59&&Array.isArray(p.failures)&&p.failures.length===0);
  }
  add("restored_objects_and_modes_pass",stage.postcheck.restored_objects.status==="passed"&&stage.postcheck.restored_objects.count===59&&stage.postcheck.mode_failures.length===0&&run.failure_import_modes.status==="passed");
  add("runtime_contract_exact",eq(run.runtime,C.runtime));
  for(const [name,p] of [["before",run.runtime_inventory_before_native],["stage",stage.postcheck.runtime],["latest",run.latest_postcheck.runtime],["failure",run.failure_runtime_postcheck]]){
    add(name+"_runtime_manifest_exact",p.status==="passed"&&p.manifest_sha256===C.runtime.inventory.sha256);
    add(name+"_runtime_inventory_exact",p.declared_records===5145&&p.actual_entries===5151&&p.declared_regular_files===4672&&p.expected_records_sha256===C.runtime_records_sha256&&p.actual_records_sha256===C.runtime_records_sha256);
    add(name+"_runtime_no_changes",p.missing.length===0&&p.extra.length===0&&p.changed.length===0);
  }
  const projectedPaths=receipt.files.map(x=>x.path),missingPaths=receipt.missing_files.map(x=>x.path);
  add("recorded_projection_status",receipt.status==="PASS_COMPLETE_COMPACT_ORIGINAL_PROJECTION_DATA"&&receipt.projection_schema===C.compact_decoder.expected_projection.projection_schema&&receipt.recorded_job_status==="failure");
  add("six_existing_three_missing_paths",receipt.file_count===6&&receipt.files.length===6&&receipt.missing_files.length===3&&eq([...projectedPaths,...missingPaths].sort(),C.compact_decoder.expected_projection.paths.slice().sort()));
  for(const r of receipt.files){
    const f=fp(F[r.path]);
    add("projected_plaintext_identity:"+r.path,f.bytes===r.bytes&&f.sha256===r.sha256&&f.git_blob_sha1===r.git_blob_sha1);
    add("projected_plaintext_crc:"+r.path,crc32(F[r.path])===r.crc32);
    add("preserved_raw_permission_modes:"+r.path,r.original_zip_mode_raw===33188&&r.original_zip_mode===420&&r.original_permission_mode===420);
    if(r.path!==C.paths.export_manifest)add("manifest_current_member:"+r.path,eq(manifest.members[r.path],{bytes:r.bytes,sha256:r.sha256}));
  }
  add("projected_total_plaintext_bytes",receipt.raw_bytes===1576730&&receipt.raw_bytes===receipt.files.reduce((n,r)=>n+r.bytes,0));
  add("recorded_projection_limits",receipt.raw_bytes<=C.compact_decoder.expected_projection.raw_bound&&receipt.compressed_bytes<=C.compact_decoder.expected_projection.compressed_bound&&receipt.chunk_count===16);
  add("three_exact_stage_object_absences",eq(missingPaths.slice().sort(),[C.paths.object,C.prefix+"evidence/"+C.target.module.split(".").pop()+".official_replay.log",C.prefix+"evidence/"+C.target.module.split(".").pop()+".imported_audit.log"].sort()));
  for(const p of missingPaths)add("missing_from_saved_projection_and_manifest:"+p,!Object.hasOwn(F,p)&&!Object.hasOwn(manifest.members,p)&&receipt.missing_files.find(r=>r.path===p).reason==="absent_from_preserved_original");
  add("new_trace_not_exported",!Object.hasOwn(manifest.members,C.paths.trace));
  add("no_other_current_new_object",Object.keys(manifest.members).filter(p=>p.startsWith(C.prefix+"objects/")).length===0);
  add("manifest_failed_current_export",manifest.job_status==="failure"&&manifest.schema==="p196-r64-eighteenth-case-exclusion-evidence-export-v1");
  add("manifest_preserves_export_boundaries",manifest.old_import_roots_exported===false&&manifest.provider_cache_exported===false&&manifest.runtime_binary_archive_exported===false&&eq(manifest.allowed_new_objects,[C.paths.object]));
  add("ten_historical_omissions_exact",manifest.omitted_regular_files.length===10&&manifest.omitted_regular_files.every(r=>r.reason==="not_the_new_object")&&eq(manifest.omitted_regular_files.map(r=>r.path).sort(),C.export_omission_expectation.slice().sort()));
  add("export_manifest_active_pins_identity",eq(manifest.members[C.bootstrap+"gate_pins.json"],{bytes:fp(I.activePins).bytes,sha256:fp(I.activePins).sha256}));
  const bootstrap=parse(F[C.paths.bootstrap_log]);
  add("bootstrap_preflight59_passed",bootstrap.status==="preflight_passed"&&bootstrap.native_processes_started===0&&eq(bootstrap.scope,run.scope));
  add("failure_ledger_actual_identity",Object.keys(actual).every(k=>ledger[k]===actual[k])&&ledger.branch===C.branch&&ledger.fence===2);
  add("original_log_slot_closed_once",ledger.original_log.limit===1&&ledger.original_log.used===1&&ledger.original_log.status==="CLOSED_COMPLETE_DURABLE_CUSTODY"&&ledger.original_log.custody_commit===G.log_commit.sha&&eq(ledger.original_log.binding,fp(O["original.log"])));
  add("artifact_slot_unrequested",ledger.original_artifact.limit===1&&ledger.original_artifact.used===0&&ledger.original_artifact.status==="UNREQUESTED");
  add("decoder_once_success_verifier_never",ledger.decoder_invocations===1&&ledger.decoder_status==="COMPLETED_ONCE"&&ledger.success_verifier_invocations===0&&ledger.original_intake_owner==="Root64");
  add("original_ledger_transition_preserved",originalLedger.original_log.used===1&&originalLedger.original_log.status==="RECEIVED_COMPLETE_PENDING_DURABLE_CUSTODY"&&originalLedger.decoder_invocations===0&&originalLedger.success_verifier_invocations===0&&eq(originalLedger.original_log.binding,ledger.original_log.binding));
  add("artifact_metadata_only_exact_run",artifacts.length===1&&artifacts[0].id===17980815921&&artifacts[0].workflow_run.id===actual.run_id&&artifacts[0].workflow_run.head_sha===actual.head&&artifacts[0].workflow_run.head_branch===C.branch);
  add("artifact_metadata_not_member_custody",artifacts[0].size_in_bytes===83091725&&receipt.original_inner_archive.bytes===84966415&&ledger.original_artifact.used===0);
  add("root_assessment_same_five_errors",eq(assessment.errors.map(e=>e.line),expectedErrors));
  add("root_location_correction_preserved",history.location_correction.initial_description==="public proof obligations"&&history.location_correction.correct_location==="private declaration38 grand_predecessor_nineteen_bound"&&eq(assessment.location_correction,history.location_correction));
  add("root_marker_selector_history_preserved",history.initial_marker_assessment.checks.filter(x=>!x.pass).length===1&&history.initial_marker_assessment.checks.find(x=>!x.pass).name==="50_exact_physical_markers"&&history.correction.exact_match_after_removing_one_LF===true&&history.correction.source_and_log_unchanged===true);
  add("root_assessment_rejects_acceptance",assessment.native_acceptance===false&&assessment.markers_do_not_establish_successful_elaboration===true&&assessment.success_verifier_invoked===false&&assessment.archive_inflation_claimed===false);
  add("root_corrected_assessment17_saved",assessment.count===17&&assessment.checks.length===17&&assessment.checks.every(x=>x.pass));
  add("no_provider_decoder_verifier_repeats",history.original_provider_repeats===0&&history.decoder_repeats===0&&history.verifier_invocations===0);
  const failed=checks.filter(x=>!x.pass);
  return {schema:1,status:failed.length?"FAIL_SAVED_CASE39_FAILURE_DATA_REVIEW":"PASS_SAVED_CASE39_FAILURE_DATA_REVIEW_REJECT_NATIVE_ACCEPTANCE",count:checks.length,failed,checks,
    failure:{...actual,returncode:stage.returncode,seconds:stage.seconds,private_declaration:"grand_predecessor_nineteen_bound",declaration_index:38,start_line:start,next_marker_line:next,error_lines:errors.map(e=>e.line),new_object:null,official_replay:null,full_type_audit:null,native_acceptance:false},
    execution:{new_failure_DATA_only:true,original_provider_requests:0,decoder_invocations:0,success_verifier_invocations:0,Lean_or_project_execution:0,historical_178_context_suite_reruns:0,historical_85_metadata_suite_reruns:0},
    limitations:["The six saved decoded plaintext members are checked directly; the compact decoder is not invoked again.","The complete original log is hashed as text; no archive is rehydrated and whole-archive metadata is not recomputed from the selected members.","Accepted-object and runtime conclusions are consistency checks against the saved native postchecks, not a new filesystem inventory.","All 50 progress markers are diagnostic output and do not establish successful elaboration or acceptance.","This review does not approve or implement a source repair."]};
}
