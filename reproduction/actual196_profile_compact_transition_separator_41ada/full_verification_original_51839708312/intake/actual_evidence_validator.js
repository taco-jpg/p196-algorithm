function validateCompactRecovery(I, sha, utf8) {
  let checks=0; const need=(p,m)=>{checks++;if(!p)throw Error(m);};
  const stable=x=>x===null||typeof x!=='object'?JSON.stringify(x):Array.isArray(x)?'['+x.map(stable).join(',')+']':'{'+Object.keys(x).sort().map(k=>JSON.stringify(k)+':'+stable(x[k])).join(',')+'}';
  const same=(a,b,m)=>need(stable(a)===stable(b),m);
  const keys=(x,n,m)=>need(Object.keys(x).length===n,m);
  const H=x=>sha(x);
  const ROOT='/workspace/scratch/41adaf5a294f';
  const D=ROOT+'/profile_compact_transition_separator/official_recovery1';
  const BASE=ROOT+'/anchored_successor_normalization/native/lean';
  const M='P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactTransitionSeparator';
  const short='ProfileCompactTransitionSeparator';
  const parse=(r)=>JSON.parse(I.raw[r]);
  const report=parse('official_recovery_report'),inv=parse('official_invocation'),receipt=parse('official_receipt');
  const context=parse('execution_context'),restored=parse('restored_inputs');
  const recoveryPlan=JSON.parse(I.source['plan.json']),strict=JSON.parse(I.source['reference/original_plan.json']);
  const requirements=JSON.parse(I.source['requirements.json']),manifest=JSON.parse(I.source['source_manifest.json']);
  const compile=JSON.parse(I.source['reference/compile_receipt.json']);
  const row=strict.modules[0],qualified=row.endpoints.map(e=>row.namespace+'.'+e);
  need(I.binding.source_commit==='4fd2ad126b5a4d2689e904477296bb009ca96348'&&I.binding.run_id===51839708312&&I.binding.job_id===160267396869&&I.binding.run_attempt===1,'Exact original identity');
  need(I.run.id===I.binding.run_id&&I.run.head_sha===I.binding.source_commit&&I.run.run_attempt===1&&I.run.status==='completed'&&I.run.conclusion==='success','Terminal original provider run');
  need(I.jobs.total_count===1&&I.jobs.jobs[0].id===I.binding.job_id&&I.jobs.jobs[0].run_id===I.run.id&&I.jobs.jobs[0].head_sha===I.run.head_sha&&I.jobs.jobs[0].status==='completed'&&I.jobs.jobs[0].conclusion==='success','Terminal original provider job');
  need(I.artifacts.total_count===1&&I.artifacts.artifacts.length===1,'Single retained original artifact');
  const artifact=I.artifacts.artifacts[0];
  need(artifact.id===17870190617&&artifact.size_in_bytes===5738842&&artifact.digest==='sha256:4efc06c432318c8e58ee335d4753005633c0d938aeb22bfc73dfb3db90986631'&&!artifact.expired,'Actual untouched artifact identity');
  need(artifact.workflow_run.id===I.run.id&&artifact.workflow_run.head_sha===I.run.head_sha,'Artifact source provenance');
  need(I.binding.original_log_fetches===1&&I.binding.decoder_invocations===1&&I.binding.archive_reads===0&&I.binding.compile_calls===0&&I.binding.proof_calls===0,'Sole evidence intake; no proof execution');
  need(I.decoder.status==='PASS_EXACT_RAW_DIAGNOSTIC_BYTES_ONLY'&&I.decoder.records.length===21&&Object.keys(I.raw).length===18&&I.decoder.frames===842,'Exact decoded evidence counts');
  for(const [role,raw] of Object.entries(I.raw)){need(H(raw)===I.roles[role].sha256&&utf8(raw).length===I.roles[role].bytes,'Original raw role '+role);}
  for(const role of ['coordinator_failure','restoration_failure','native_runtime_failed'])need(I.decoder.records.some(r=>r.role===role&&r.status==='ABSENT_FROM_THIS_EXECUTION'),'No new failure role '+role);
  need(context.source_commit===I.run.head_sha&&context.original_run.id===I.run.id&&context.original_run.run_attempt===1,'Original execution context');
  same(context.dispatch,I.dispatch,'Exact dispatch copied into original context');
  need(context.dispatch_sha256===I.binding.dispatch_sha256&&context.execution_review_sha256===I.binding.execution_review_sha256,'Root authority identities');
  same(context.bindings,I.activationPins,'All actual activation pins');
  need(H(I.source['plan.json'])===context.plan_sha256&&H(I.source['source_manifest.json'])===context.source_manifest_sha256,'Recovery original plan/manifest identities');
  need(H(I.source['reference/original_plan.json'])===inv.plan_sha256&&inv.plan_sha256===recoveryPlan.original_plan_sha256,'Unchanged original strict plan');
  need(H(I.source['reference/original_batch_stage_authorization.json'])===recoveryPlan.original_authorization_sha256,'Unchanged original authorization');
  need(compile.status==='COMPILER_SUCCESS'&&compile.returncode===0&&compile.source_sha256===row.source_sha256&&compile.object_sha256===row.object_sha256&&compile.object_bytes===72152,'Original successful compile reused');
  need(H(I.source['reference/compile_receipt.json'])===row.compile_receipt_sha256&&row.compile_receipt_sha256===report.original_compile_receipt_sha256,'Original compile receipt preserved');
  need(compile.virtual_memory_limit_bytes===8589934592&&compile.timeout_seconds===60&&compile.command.includes('-j1')&&compile.command.includes('-DwarningAsError=true'),'Original strict compiler limits');
  need(compile.protected_inputs_unchanged===true,'Original strict compile preservation');
  same(compile.protected_inputs_before,compile.protected_inputs_after,'Original compile before/after maps');
  keys(compile.protected_inputs_before,1710,'Original compile input count');
  keys(strict.files,1720,'Original strict file count');
  keys(strict.accepted_module_pins,84,'Actual accepted dependency count');
  need(!Object.keys(strict.accepted_module_pins).some(k=>k.endsWith('.ProfileSeparatorCharacterization')),'Characterization remains evidence, not import');
  const closure={...strict.accepted_module_pins,[M]:{source:row.source_sha256,object:row.object_sha256}};
  keys(closure,85,'Target transitive closure count');
  same(strict.closures[short],closure,'Strict transitive closure');
  for(const [mod,pins] of Object.entries(closure)){
    same(receipt.before[mod],pins,'Receipt before source/object '+mod);
    same(receipt.after[mod],pins,'Receipt after source/object '+mod);
    same(inv.expected_closure[mod],pins,'Invocation actual source/object '+mod);
  }
  same(Object.keys(receipt.before).sort(),Object.keys(closure).sort(),'Exact before closure domain');
  same(Object.keys(receipt.after).sort(),Object.keys(closure).sort(),'Exact after closure domain');
  same(Object.keys(inv.expected_closure).sort(),Object.keys(closure).sort(),'Exact invocation closure domain');
  need(receipt.status==='PASS'&&inv.status==='PASS'&&receipt.module===M&&inv.module===M,'Genuine successful original official receipts');
  need(inv.wrapper_sha256===recoveryPlan.wrapper_sha256&&inv.helper_sha256===recoveryPlan.helper_sha256,'Reviewed wrapper and helper identities');
  need(inv.official_receipt_sha256===I.roles.official_receipt.sha256,'Original receipt referenced by invocation');
  need(receipt.source_recompile===false&&inv.source_recompile===false&&inv.accepted_import_replays===0,'Same-object-only verification');
  need(receipt.address_space_limit_bytes===8589934592&&receipt.timeout_per_step===1200,'Strict official limits');
  need(receipt.checker_sha256===strict.checker_sha256&&receipt.compiler_sha256===strict.compiler_sha256,'Pinned checker/compiler');
  need(receipt.environment.LEAN_PATH===BASE&&receipt.environment.LEAN_NUM_THREADS==='1','Pinned official environment');
  same(receipt.endpoints,qualified,'Ordered imported endpoint scope');
  need(receipt.steps.length===2,'One replay plus one two-endpoint audit process');
  const [kernel,audit]=receipt.steps;
  need(kernel.stage==='official_kernel_replay'&&kernel.returncode===0&&kernel.command.length===3&&kernel.command[1]==='--verbose'&&kernel.command[2]===M,'Actual same-object checker command');
  need(audit.stage==='imported_axiom_audit'&&audit.returncode===0,'Actual fresh imported audit command');
  same(audit.command.slice(1,4),['-j1','-s65536','-DwarningAsError=true'],'Strict fresh audit flags');
  need(audit.command[4]===I.roles.audit_query.original_path&&audit.command.length===5,'Actual original audit query path');
  need(kernel.log_sha256===I.roles.kernel_log.sha256&&audit.log_sha256===I.roles.audit_log.sha256,'Exact original logs');
  need(Number.isFinite(kernel.seconds)&&kernel.seconds>=0&&Number.isFinite(audit.seconds)&&audit.seconds>=0,'Actual original timings');
  need(I.raw.kernel_log==='replaying '+M+'\n','Original checker replay log');
  const query='import '+M+'\n'+qualified.map(e=>'#print axioms '+e+'\n').join('');
  need(I.raw.audit_query===query,'Exact fresh imported query bytes');
  const matches=[...I.raw.audit_log.matchAll(/'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/g)];
  need(matches.length===2&&I.raw.audit_log.replace(/'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/g,'').trim()==='','Complete original audit log');
  const axioms={};
  matches.forEach((m,i)=>{need(m[1]===qualified[i],'Audit order '+i);const a=m[2]===undefined?[]:m[2].split(',').map(s=>s.trim()).filter(Boolean);need(a.every(x=>['propext','Classical.choice','Quot.sound'].includes(x)),'Only allowed axioms '+i);axioms[m[1]]=a;});
  same(axioms,inv.ordered_axiom_audit,'Invocation ordered actual axiom map');
  same(axioms,report.ordered_axiom_audit,'Report ordered actual axiom map');
  const expected=JSON.parse(I.source['expected_original_protected_map.json']);
  keys(expected,1888,'Original official protection count');
  same(Object.keys(inv.protected_before).sort(),Object.keys(expected).sort(),'Exact before protection domain');
  same(Object.keys(inv.protected_after).sort(),Object.keys(expected).sort(),'Exact after protection domain');
  for(const [p,h] of Object.entries(expected)){
    need(inv.protected_before[p]===h,'Original official before pin '+p);
    need(inv.protected_after[p]===h,'Original official after pin '+p);
  }
  for(const [p,pin] of Object.entries(strict.files))need(expected[p]===pin.sha256,'All original relative strict pins '+p);
  for(const [mod,pin] of Object.entries(strict.accepted_module_pins)){
    const base=BASE+'/'+mod.replaceAll('.','/');
    need(expected[base+'.lean']===pin.source&&expected[base+'.olean']===pin.object,'Exact imported absolute source/object '+mod);
  }
  need(restored.status==='EXACT_ALL_ACCEPTED_PRIOR_PATHS_RESTORED'&&restored.requirements_sha256===H(I.source['requirements.json']),'Exact original restoration receipt');
  keys(restored.restored_files,1732,'Restored path count');
  need(requirements.destinations.length===1732&&Object.keys(requirements.contents).length===1142,'Reviewed restoration inventory');
  const complete={};
  const add=(path,hash)=>{need(!Object.hasOwn(complete,path)||complete[path]===hash,'Nonconflicting protection '+path);complete[path]=hash;};
  for(const row of requirements.destinations){need(restored.restored_files[row.path]===row.sha256,'Restored original pin '+row.path);add(row.path,row.sha256);}
  for(const row of manifest.files)add(D+'/prepared_source/'+row.path,row.sha256);
  add(D+'/prepared_source/source_manifest.json',H(I.source['source_manifest.json']));
  add(D+'/prepared_source/execution_review.json',I.binding.execution_review_sha256);
  add(D+'/prepared_source/dispatch.json',I.binding.dispatch_sha256);
  add(D+'/prepared_source/'+recoveryPlan.original_compile_acceptance.path,recoveryPlan.original_compile_acceptance.sha256);
  for(const [suffix,role] of [['execution_context.json','execution_context'],['hosted_runtime/NATIVE_RUNTIME_READY.json','native_runtime_ready'],['hosted_official_recovery/runtime_layout_receipt.json','runtime_layout_receipt'],['recovery_started.json','recovery_started']])add(D+'/'+suffix,I.roles[role].sha256);
  keys(complete,1787,'Exact complete recovery protection domain');
  same(Object.keys(report.complete_recovery_protected_before).sort(),Object.keys(complete).sort(),'Complete recovery before domain');
  same(Object.keys(report.complete_recovery_protected_after).sort(),Object.keys(complete).sort(),'Complete recovery after domain');
  for(const [p,h] of Object.entries(complete)){
    need(report.complete_recovery_protected_before[p]===h,'Recovery before pin '+p);
    need(report.complete_recovery_protected_after[p]===h,'Recovery after pin '+p);
  }
  for(const [p,h] of Object.entries(compile.protected_inputs_before))need(complete[p.startsWith('/')?p:ROOT+'/'+p]===h,'Original compile evidence retained '+p);
  need(restored.p196_compilations===0&&restored.p196_replays===0&&restored.original_bytes_reconstructed_or_recompiled===false,'No imported rebuild or proof in restoration');
  need(restored.git_blob_transport_log_sha256===I.roles.git_blob_transport_attempts.sha256&&restored.git_blob_transport_log_bytes===I.roles.git_blob_transport_attempts.bytes,'Exact restoration transport history');
  const ready=parse('native_runtime_ready');
  need(ready.status==='READY_PINNED_TOOLS_ONLY'&&ready.checker_sha256===receipt.checker_sha256&&ready.lean_sha256===receipt.compiler_sha256&&ready.p196_compilations===0&&ready.p196_replays===0,'Separate runtime exact tools');
  need(report.status==='FULL_KERNEL_PASS_ONE_MODULE_TWO_ENDPOINTS'&&report.module===M&&report.module_count===1&&report.endpoint_count===2&&report.accepted_dependency_modules===84&&report.target_closure===85,'Actual recovery result scope');
  same(report.provider,{head:I.run.head_sha,run_id:I.run.id,attempt:1},'Actual report provider');
  need(report.original_compile_run_id===51834679383&&report.original_compile_job_id===160251290043&&report.original_compile_source==='c3e49d72d80b7e64ad46624290da422532ba4418','Retained original successful compile provenance');
  need(report.original_object_sha256===row.object_sha256&&report.original_object_bytes===72152&&report.original_plan_sha256===inv.plan_sha256,'Unchanged original object and plan');
  need(report.original_authorization_sha256===recoveryPlan.original_authorization_sha256&&report.original_failed_wrapper_sha256===recoveryPlan.original_wrapper_sha256,'Original zero-helper failure retained');
  need(report.recovery_wrapper_sha256===inv.wrapper_sha256&&report.recovery_guard_sha256===recoveryPlan.recovery_guard_sha256&&report.recovery_plan_sha256===H(I.source['plan.json']),'Exact new recovery sources');
  need(report.original_compiled_acceptance_sha256===recoveryPlan.original_compile_acceptance.sha256&&report.independent_execution_review_sha256===I.binding.execution_review_sha256,'Actual independent boundaries');
  need(report.official_receipt_sha256===I.roles.official_receipt.sha256&&report.invocation_receipt_sha256===I.roles.official_invocation.sha256,'Exact original result references');
  need(report.original_protected_key_count===1888&&report.protected_inputs_unchanged===true,'Original protected outcome');
  for(const k of ['compile_calls','old_import_compiles','old_proof_replays','Characterization_calls','native_queries','solver_calls'])need(report[k]===0,'No extra work '+k);
  need(report.source_recompile===false&&report.official_wrapper_calls===1&&report.official_helper_calls===1&&report.fresh_kernel_replays===1&&report.fresh_endpoint_audits===2&&inv.official_replays===1&&inv.fresh_endpoint_audits===2,'Exact one-time new proof counts');
  const start=parse('official_wrapper_started');
  need(start.official_wrapper_calls===1&&start.official_helper_calls===null&&start.helper_dispatch_status==='UNKNOWN_UNTIL_ORIGINAL_HELPER_EVIDENCE','Pre-dispatch uncertainty retained');
  need(recoveryPlan.original_outer_wrapper_starts===1&&recoveryPlan.original_helper_calls===0,'Old wrapper1/helper0 stays distinct from new proof1');
  return {schema:'p196-compact-original-official-recovery-evidence-validation-v1',status:'PASS_ORIGINAL_SAME_OBJECT_ONE_MODULE_TWO_ENDPOINT_EVIDENCE',checks,
    source_commit:I.run.head_sha,run_id:I.run.id,job_id:I.binding.job_id,run_attempt:1,module_count:1,endpoint_count:2,
    accepted_imports:84,target_closure:85,original_compile_protections:1710,original_strict_files:1720,original_official_keys:1888,recovery_protections:1787,restored_paths:1732,
    original_source_sha256:row.source_sha256,original_object_sha256:row.object_sha256,original_object_bytes:72152,
    official_receipt_sha256:I.roles.official_receipt.sha256,invocation_sha256:I.roles.official_invocation.sha256,ordered_axiom_audit:axioms,
    original_log_fetches:1,decoder_invocations:1,archive_downloads:0,archive_scans:0,source_recompile:false,old_proof_replays:0,validation_compiler_calls:0,validation_checker_calls:0,
    original_failed_wrapper_starts:1,original_failed_helper_calls:0,new_original_kernel_replays:1,new_original_endpoint_audits:2,
    raw_receipts_rewritten:false,independent_full_acceptance:'PENDING_ROOT_REVIEW'};
}