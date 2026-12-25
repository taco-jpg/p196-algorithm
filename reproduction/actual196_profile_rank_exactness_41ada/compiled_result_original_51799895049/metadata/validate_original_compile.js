function validateRankExactnessOriginalCompile(ctx, hashText) {
  const checks = [];
  function need(value, label) { checks.push({label, pass:!!value}); if (!value) throw Error(label); }
  function canonical(value) { if (Array.isArray(value)) return '['+value.map(canonical).join(',')+']'; if (value && typeof value==='object') return '{'+Object.keys(value).sort().map(k=>JSON.stringify(k)+':'+canonical(value[k])).join(',')+'}'; return JSON.stringify(value); }
  function same(a,b) { return canonical(a)===canonical(b); }
  const f=ctx.decoded.files, plan=ctx.plan, inputs=ctx.inputs, inventory=ctx.inventory;
  const module=plan.module, root='/workspace/scratch/41adaf5a294f';
  const base=root+'/anchored_successor_normalization/native/lean';
  const target=base+'/'+module.replaceAll('.','/')+'.lean';
  const stage='/tmp/p196_profile_rank_exactness_compile_staging/ProfileRankExactness/attempt_0001';
  const attempt=root+'/profile_rank_exactness/first_compile/compile_history/ProfileRankExactness/attempt_0001';
  function record(role) { need(!!f[role] && typeof f[role].utf8==='string','Original raw UTF8 role '+role); need(hashText(f[role].utf8)===f[role].sha256,'Original raw hash '+role); return JSON.parse(f[role].utf8); }
  need(ctx.decoded.status==='PASS_EXACT_RAW_DIAGNOSTIC_BYTES_ONLY' && ctx.decoded.records.length===23 && Object.keys(f).length===20,'Complete original 23-role/20-body custody');
  need(ctx.log_fetch.original_log_fetch_calls===1 && ctx.decode_receipt.decoder_invocations===1 && ctx.decode_receipt.original_log_fetches===1,'Sole original read and decode');
  need(ctx.run.id===51799895049 && ctx.job.id===160140455620 && ctx.job.run_id===ctx.run.id &&
       ctx.run.head_sha===ctx.job.head_sha && ctx.run.head_sha==='015764b6d46276b62f8e0a73ba6fcfdbed309b61' &&
       ctx.run.run_attempt===1 && ctx.job.run_attempt===1 && ctx.run.head_branch===plan.branch &&
       ctx.run.path===plan.workflow_path && ctx.run.event==='push','Original run/job/source/attempt');
  need(ctx.run.status==='completed' && ctx.job.status==='completed' && ctx.run.conclusion==='success' && ctx.job.conclusion==='success','Original provider terminal status');
  need(ctx.artifact.id===17854790732 && ctx.artifact.expired===false &&
       ctx.artifact.workflow_run.id===ctx.run.id && ctx.artifact.workflow_run.head_sha===ctx.run.head_sha &&
       ctx.artifact.digest==='sha256:d44b8e19af85fcfd0a6938a4fd851b0a533e63edbdd880f309adeb81b731f22c','Original always-retained artifact descriptor only');
  need(!f.coordinator_failure && !f.restoration_failure && !f.native_runtime_failed,'No original failure body');
  const cr=record('compiler_stage_receipt'), started=record('compiler_stage_started'), mirrors=record('compiler_stage_mirrors');
  const invocation=record('compile_invocation'), installation=record('installation_receipt'), report=record('compiled_only_report');
  const restored=record('restored_inputs'), ready=record('native_runtime_ready');
  need(cr.status==='COMPILER_SUCCESS' && cr.returncode===0 && cr.module===module,'Original successful strict compiler receipt');
  need(cr.source_sha256===plan.source_sha256 && cr.harness_sha256===plan.harness_sha256 &&
       cr.compiler_sha256===plan.runtime.compiler_sha256,'Original source/harness/compiler identities');
  const lean=root+'/anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean';
  need(same(cr.command,[lean,'-j1','-s262144','-DwarningAsError=true','-o',stage+'/module.olean',target]),'Exact strict original compiler command');
  need(cr.timeout_seconds===60 && cr.virtual_memory_limit_bytes===8589934592 && cr.official_replay===false && cr.old_import_build===false,'Original compile-only resource boundary');
  need(cr.stage_path===stage && cr.workspace_attempt===attempt && cr.LEAN_PATH===base &&
       cr.LEAN_SYSROOT===lean.slice(0,-9),'Original isolated paths and toolchain');
  const old={}; need(inputs.protected_files.length===1180,'Exact reviewed input count');
  for (const row of inputs.protected_files) { need(!(row.path in old),'Unique reviewed input '+row.path); old[row.path]=row.sha256; }
  const expected={...old,[target]:plan.source_sha256};
  need(Object.keys(expected).length===1181 && same(cr.protected_inputs_before,expected) &&
       same(cr.protected_inputs_after,expected) && cr.protected_inputs_unchanged===true,'All 1181 exact original protections unchanged');
  need(started.status==='RUNNING' && started.module===module && started.source_sha256===cr.source_sha256 &&
       same(started.command,cr.command) && same(started.protected_inputs_before,expected),'Original started record linkage');
  need(same(restored.restored_files,old) && restored.requirements_sha256===plan.requirements_sha256 &&
       restored.source_object_import_pairs===81 && restored.p196_compilations===0 && restored.p196_replays===0 &&
       restored.original_bytes_reconstructed_or_recompiled===false,'Exact accepted input byte restoration');
  need(invocation.status==='NEW_COMPILER_HELPER_STARTING' && invocation.source_commit===ctx.run.head_sha &&
       invocation.source_sha256===cr.source_sha256 && invocation.harness_sha256===cr.harness_sha256 &&
       same(invocation.command,plan.compiler_command) && same(invocation.prior_protected_files,old) &&
       invocation.compile_helper_invocations===1 && invocation.old_import_compiles===0 &&
       invocation.old_proof_replays===0 && invocation.official_replays===0,'Sole new-target helper invocation');
  need(installation.status==='EXACT_NEW_SOURCE_INSTALLED_NO_COMPILER_CALL' &&
       installation.source_sha256===cr.source_sha256 && installation.harness_sha256===cr.harness_sha256 &&
       installation.inputs_sha256===plan.execution_inputs_sha256 &&
       installation.compile_contract_sha256===plan.compile_contract_sha256 &&
       installation.old_protected_rows===1180 && installation.old_protected_inputs_unchanged===true &&
       installation.compiler_calls===0 && installation.checker_calls===0 &&
       invocation.installation_receipt_sha256===f.installation_receipt.sha256,'Original no-build source installation');
  need(f.compiler_stage_source_snapshot.utf8===ctx.source && f.compiler_stage_source_snapshot.sha256===cr.source_sha256 &&
       f.compiler_stage_source_snapshot.bytes===3987,'Exact original source snapshot');
  need(f.compiler_stage_object.sha256===cr.object_sha256 && f.compiler_stage_object.bytes===cr.object_bytes &&
       Number.isSafeInteger(cr.object_bytes) && cr.object_bytes>=64 && f.compiler_stage_object.base64.startsWith('b2xlYW4'),'Genuine original binary object and olean magic');
  need(f.compiler_stage_log.sha256===cr.compiler_log_sha256 &&
       f.compiler_workspace_log.utf8===f.compiler_stage_log.utf8 &&
       f.compiler_workspace_receipt.utf8===f.compiler_stage_receipt.utf8,'Exact original log and receipt mirrors');
  need(mirrors.receipt_sha256===f.compiler_stage_receipt.sha256 &&
       same(Object.keys(mirrors.mirrors).sort(),['attempt_object','compiler.log','installed_object','receipt.json','source.lean.snapshot'].sort()) &&
       Object.values(mirrors.mirrors).every(r=>r.status==='MATCH'),'Original five mirror outcomes');
  const allowed=new Set(['propext','Classical.choice','Quot.sound']), observed=[], audits={};
  const raw=f.compiler_stage_log.utf8; let position=0;
  const pattern=/\s*'([^'\r\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*/y;
  while(position<raw.length) {
    pattern.lastIndex=position; const m=pattern.exec(raw); need(m!==null,'Exact original compiler audit record '+observed.length);
    const values=m[2]===undefined?[]:m[2].split(',').map(x=>x.trim()).filter(Boolean);
    need(!(m[1] in audits) && new Set(values).size===values.length && values.every(x=>allowed.has(x)),'Original endpoint standard axioms '+m[1]);
    observed.push(m[1]);audits[m[1]]=values;position=pattern.lastIndex;
  }
  need(same(observed,plan.endpoints) && observed.length===3,'Exact three ordered original compiler endpoint prints');
  const closure={}; for(const row of inventory.modules) closure[row.module]={source:row.source_sha256,object:row.object_sha256};
  need(Object.keys(closure).length===81,'All 81 already accepted imports');
  closure[module]={source:cr.source_sha256,object:cr.object_sha256};
  need(report.status==='COMPILED_ONLY_OFFICIAL_PENDING' && report.module===module && report.run_id===ctx.run.id &&
       report.run_attempt===1 && report.source_commit===ctx.run.head_sha && report.source_sha256===cr.source_sha256 &&
       report.object_sha256===cr.object_sha256 && report.object_bytes===cr.object_bytes,'Original compiled-only report target binding');
  need(report.compile_receipt_sha256===f.compiler_stage_receipt.sha256 &&
       report.compile_started_sha256===f.compiler_stage_started.sha256 &&
       report.compiler_log_sha256===f.compiler_stage_log.sha256 &&
       report.source_snapshot_sha256===f.compiler_stage_source_snapshot.sha256 &&
       report.harness_sha256===cr.harness_sha256 && report.hosted_plan_sha256===ctx.plan_sha256,'Original compiled-only evidence linkage');
  need(report.compile_helper_invocations===1 && report.new_target_compilations===1 &&
       report.accepted_dependencies===81 && report.original_protected_paths===1180 &&
       report.actual_compile_protection_entries===1181 && report.old_inputs_unchanged===true &&
       same(report.complete_closure,closure) && Object.keys(report.complete_closure).length===82,'Original additive82 closure and counts');
  need(report.old_import_compiles===0 && report.old_proof_replays===0 && report.official_replays===0 &&
       report.fresh_imported_axiom_audits===0 && report.full_kernel_acceptance===false &&
       same(report.planned_official_endpoints,plan.endpoints) && report.P196==='UNRESOLVED','No official or P196 claim from compilation');
  need(ready.status==='READY_PINNED_TOOLS_ONLY' && ready.lean_sha256===plan.runtime.compiler_sha256 &&
       ready.checker_sha256===plan.runtime.checker_sha256 && ready.manifest_sha256===plan.runtime.manifest_sha256 &&
       ready.bundle_sha256===plan.runtime.bundle_sha256 && ready.p196_compilations===0 && ready.p196_replays===0 &&
       ready.whole_workflow_catalog_failure_preserved===true,'Original runtime READY and retained historical catalogue status');
  return {schema:'p196-rank-exactness-original-strict-compile-byte-readback-v1',
    status:'PASS_ORIGINAL_STRICT_COMPILE_BYTE_READBACK_OFFICIAL_PENDING',
    checks:checks.length,checks_passed:checks.every(x=>x.pass),check_records:checks,
    module,source_sha256:cr.source_sha256,object_sha256:cr.object_sha256,object_bytes:cr.object_bytes,
    compile_receipt_sha256:f.compiler_stage_receipt.sha256,compiler_log_sha256:f.compiler_stage_log.sha256,
    compiled_only_report_sha256:f.compiled_only_report.sha256,original_runtime_READY_sha256:f.native_runtime_ready.sha256,
    accepted_dependencies:81,target_closure:82,original_protection_entries:1181,original_inputs:1180,
    original_run_id:ctx.run.id,original_job_id:ctx.job.id,original_source_commit:ctx.run.head_sha,
    wall_seconds:cr.wall_seconds,max_rss_kib:cr.max_rss_kib,original_compiler_axioms:audits,
    actual_original_compile_calls:1,compiler_calls_here:0,checker_calls_here:0,
    original_log_fetches:1,original_log_decodes:1,artifact_downloads:0,archive_scans:0,
    official_replays:0,fresh_imported_axiom_audits:0,full_kernel_acceptance:false,independent_compiled_acceptance:null};
}
