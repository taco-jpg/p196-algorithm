function validateLoopCutOriginalOfficialEvidence(input, hashText) {
  let checks=0;
  function need(v,label){checks++;if(!v)throw Error(label);}
  function canonical(x){if(Array.isArray(x))return x.map(canonical);if(x&&typeof x==='object')return Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])]));return x;}
  function same(a,b,label){need(JSON.stringify(canonical(a))===JSON.stringify(canonical(b)),label);}
  const raw=input.raw, f=input.files, p=JSON.parse(raw.actual_official_plan), h=input.hosted_plan;
  const inv=JSON.parse(raw.official_invocation), off=JSON.parse(raw.official_stage_receipt);
  const report=JSON.parse(raw.official_execution_report), freeze=JSON.parse(raw.actual_freeze_receipt);
  const restored=JSON.parse(raw.restored_inputs), context=JSON.parse(raw.coordinator_context), completion=JSON.parse(raw.coordinator_completion);
  const compile=JSON.parse(input.original_compile_raw), compiled=JSON.parse(input.original_compiled_report_raw);
  const ROOT='/workspace/scratch/41adaf5a294f', LEAN=ROOT+'/anchored_successor_normalization/native/lean';
  const target=p.modules[0], module=target.module, endpoint=target.namespace+'.'+target.endpoints[0];
  need(input.files_exported===22 && Object.keys(raw).length===22 && input.fixed_roles===25,'exact original diagnostic custody counts');
  for(const [role,text] of Object.entries(raw)){const pin=hashText(text);need(pin.sha256===f[role].sha256 && pin.bytes===f[role].bytes,'original raw body '+role);}
  need(raw.actual_official_plan===input.expected_plan_raw,'actual metadata freezer output equals exact reviewed strict plan bytes');
  need(hashText(raw.actual_official_plan).sha256===h.official_plan_sha256,'actual plan pin');
  need(p.module_count===1 && p.endpoint_count===1 && p.modules.length===1 && target.endpoints.length===1,'one module and endpoint');
  need(module==='P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileReachLoopCut','exact target module');
  need(target.source_sha256===h.source_sha256 && target.object_sha256===h.object_sha256 && target.object_bytes===182928,'same source and original object');
  need(target.compile_receipt_sha256===hashText(input.original_compile_raw).sha256 && target.compile_receipt_sha256===h.compile_receipt_sha256,'same original compile receipt bytes');
  need(compile.status==='COMPILER_SUCCESS' && compile.returncode===0 && compile.official_replay===false && compile.old_import_build===false,'original accepted strict compile stage only');
  need(compile.object_sha256===h.object_sha256 && compile.object_bytes===182928 && compile.source_sha256===h.source_sha256,'original compile source object identity');
  need(compile.protected_inputs_unchanged===true,'original compile preservation claim');
  same(compile.protected_inputs_before,compile.protected_inputs_after,'original compile before/after map');
  need(Object.keys(compile.protected_inputs_before).length===1041,'original compile map count');
  need(hashText(input.original_compiled_report_raw).sha256===h.compiled_report_sha256,'original compiled report identity');
  need(compiled.source_commit===h.original_compile_source && compiled.run_id===h.original_compile_run && compiled.new_target_compilations===1 && compiled.official_replays===0,'actual original compile provenance');
  const expectedClosure={...p.accepted_module_pins,[module]:{source:h.source_sha256,object:h.object_sha256}};
  need(Object.keys(p.accepted_module_pins).length===80 && Object.keys(expectedClosure).length===81,'80 accepted imports and 81 closure');
  for(const [role,closure] of Object.entries({plan:p.closures[target.name],compile:compiled.complete_closure,before:off.before,after:off.after,invocation:inv.expected_closure,report:report.complete_closure})){
    need(Object.keys(closure).length===81,'closure count '+role);
    for(const [name,pin] of Object.entries(expectedClosure))same(closure[name],pin,'unchanged source/object pair '+role+' '+name);
  }
  const expectedProtected=Object.fromEntries(Object.entries(p.files).map(([path,row])=>[path,row.sha256]));
  need(Object.keys(expectedProtected).length===1331,'all reviewed strict file keys');
  for(const [name,pin] of Object.entries(p.accepted_module_pins)){
    expectedProtected[LEAN+'/'+name.replaceAll('.','/')+'.lean']=pin.source;
    expectedProtected[LEAN+'/'+name.replaceAll('.','/')+'.olean']=pin.object;
  }
  need(Object.keys(expectedProtected).length===1491,'1331 relative plus 160 exact absolute imported paths');
  for(const [which,map]of Object.entries({before:inv.protected_before,after:inv.protected_after})){
    need(Object.keys(map).length===1491,'full exact protection count '+which);
    for(const [path,pin]of Object.entries(expectedProtected))need(map[path]===pin,'exact protected hash '+which+' '+path);
  }
  const destinations=Object.fromEntries(input.requirements.destinations.map(r=>[r.path,r.sha256]));
  need(input.requirements.destinations.length===1332 && Object.keys(destinations).length===1332,'unique 1332 restoration destinations');
  need(restored.status==='EXACT_1332_SOURCE_BOUND_INPUTS_RESTORED' && restored.source_object_import_pairs===80,'actual original restoration scope');
  need(restored.requirements_sha256===h.requirements_sha256,'restoration requirements binding');
  need(Object.keys(restored.restored_files).length===1332,'all actual restored keys');
  for(const[path,pin]of Object.entries(destinations))need(restored.restored_files[path]===pin,'all restored original metadata '+path);
  need(input.baseline_requirements.destinations.length===1040,'original 1040 input scope');
  for(const row of input.baseline_requirements.destinations)need(destinations[row.path]===row.sha256,'unchanged preexisting input '+row.path);
  const mappings=[];
  for(const[path,pin]of Object.entries(compile.protected_inputs_before)){
    need(destinations[path]===pin,'compiled input restored '+path);
    const relative=path.startsWith(ROOT+'/')?path.slice(ROOT.length+1):path;
    need(expectedProtected[relative]===pin,'compiled input strict relative counterpart '+path);
    mappings.push({original:path,strict_key:relative,sha256:pin});
  }
  for(const[path,pin]of Object.entries(input.depth_primary.protected_inputs)){
    const relative=path.startsWith(ROOT+'/')?path.slice(ROOT.length+1):path;
    need(expectedProtected[relative]===pin,'inherited Depth protected identity '+path);
  }
  need(Object.keys(input.depth_primary.protected_inputs).length===1188,'all inherited 1188 original Depth protection keys represented');
  need(off.status==='PASS' && inv.status==='PASS' && report.status==='FULL_KERNEL_PASS_ONE_MODULE_ONE_ENDPOINT','actual first official stage success');
  need(off.module===module && inv.module===module && report.module===module,'all target identities');
  same(off.endpoints,[endpoint],'one ordered original endpoint');
  need(off.checker_sha256===h.runtime.checker_sha256 && off.compiler_sha256===h.runtime.compiler_sha256,'unchanged compiler and checker');
  need(off.source_recompile===false && off.address_space_limit_bytes===8589934592 && off.timeout_per_step===1200,'strict same-object official limits');
  need(off.environment.LEAN_NUM_THREADS==='1','one Lean thread');
  need(off.steps.length===2,'only kernel replay and imported audit stages');
  const kernel=off.steps[0],audit=off.steps[1];
  need(kernel.stage==='official_kernel_replay' && audit.stage==='imported_axiom_audit','original ordered stage names');
  same(kernel.command,[ROOT+'/anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker','--verbose',module],'exact original same-object checker command');
  const auditPath=ROOT+'/profile_reach_loop_cut/first_compile/official_gate/transport_kernel_verification/ProfileReachLoopCut/attempt_0001/AxiomAudit.lean';
  same(audit.command,[ROOT+'/anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean','-j1','-s65536','-DwarningAsError=true',auditPath],'exact imported audit-only command');
  for(const stage of off.steps)need(stage.returncode===0 && Number.isFinite(stage.seconds) && stage.seconds>=0 && stage.seconds<1200,'actual stage success and bounded runtime '+stage.stage);
  need(kernel.log_sha256===f.official_kernel_log.sha256 && audit.log_sha256===f.imported_axiom_log.sha256,'original stage log hashes');
  need(raw.official_kernel_log==='replaying '+module+'\n','exact original replay log');
  need(raw.imported_axiom_source==='import '+module+'\n#print axioms '+endpoint+'\n','actual original audit query body and target');
  const matches=[...raw.imported_axiom_log.matchAll(/'([^']+)' depends on axioms:\s*\[([^\]]*)\]/g)];
  need(matches.length===1 && matches[0][1]===endpoint,'one exact ordered audit record');
  need(raw.imported_axiom_log.replace(matches[0][0],'').trim()==='','no other audit output');
  const axioms=matches[0][2].split(',').map(s=>s.trim()).filter(Boolean);
  need(axioms.every(a=>p.allowed_axioms.includes(a)) && new Set(axioms).size===axioms.length,'only reviewed standard axioms');
  same(inv.ordered_axiom_audit,{[endpoint]:axioms},'actual invocation ordered axiom record');
  same(report.fresh_ordered_audits,inv.ordered_axiom_audit,'actual hosted ordered axiom record');
  need(inv.official_receipt_sha256===f.official_stage_receipt.sha256 && report.official_receipt_sha256===f.official_stage_receipt.sha256 && report.invocation_sha256===f.official_invocation.sha256,'original receipt chain');
  for(const [field,expected]of Object.entries({plan_sha256:h.official_plan_sha256,wrapper_sha256:h.wrapper_sha256,helper_sha256:h.helper_sha256}))need(inv[field]===expected && freeze[field]===expected,'same reviewed execution source '+field);
  need(inv.official_replays===1 && inv.fresh_endpoint_audits===1 && inv.accepted_import_replays===0 && inv.source_recompile===false,'one new replay/audit and no old replay/recompile');
  need(report.source_commit===input.source && report.run_id===input.run_id && report.run_attempt===1,'original actual official source/run/attempt');
  need(report.original_compile_source===h.original_compile_source && report.original_compile_run===h.original_compile_run && report.original_compile_receipt_sha256===h.compile_receipt_sha256,'original accepted compilation chain retained');
  for(const[field,value]of Object.entries({module_count:1,endpoint_count:1,accepted_dependencies:80,target_closure:81,original_protected_paths:1040,original_compile_protection_entries:1041,official_plan_files:1331,actual_official_protection_entries:1491,same_object_replays:1,source_recompiles:0,old_import_compiles:0,old_proof_replays:0}))need(report[field]===value,'exact hosted count '+field);
  need(report.all_restored_bytes_unchanged===true && report.P196==='UNRESOLVED','full restored preservation and limited scope');
  need(completion.status===report.status && completion.official_execution_report_sha256===f.official_execution_report.sha256 && completion.official_receipt_sha256===f.official_stage_receipt.sha256 && completion.invocation_sha256===f.official_invocation.sha256,'original coordinator completion chain');
  need(context.status==='EXACT_REVIEWED_FIRST_HOSTED_CONTEXT' && context.source_commit.sha===input.source && context.original_run.id===input.run_id && context.original_run.head_sha===input.source && context.original_run.run_attempt===1,'original start-context provenance');
  need(context.source_commit.parents.length===1 && context.source_commit.parents[0].sha==='95b6f2e25bba19a9b6ac99eedbc81ade215fd4fa','single reviewed source parent');
  need(context.source_run_listing.total_count===1 && context.source_run_listing.workflow_runs.length===1 && context.source_run_listing.workflow_runs[0].id===input.run_id,'first sole original head run');
  same(context.dispatch,input.dispatch,'actual dispatch bytes data preserved');
  need(context.independent_review_sha256===input.execution_review_sha256,'original independent execution review bound');
  need(f.original_runtime_ready.sha256===h.original_runtime_ready.sha256 && f.original_runtime_ready.bytes===h.original_runtime_ready.bytes,'unchanged original compile READY bytes');
  need(f.original_runtime_ready.path===h.original_runtime_ready.path && f.new_runtime_ready.path===h.new_official_runtime_directory+'/NATIVE_RUNTIME_READY.json','separate original and new runtime READY paths');
  need(!input.requirements.destinations.some(row=>row.path===f.new_runtime_ready.path || row.path.startsWith(h.new_official_runtime_directory+'/')),'fresh runtime disjoint from every restored original input');
  need(input.decoder_calls===1 && input.original_log_fetches===1 && input.archive_scans===0 && input.artifact_downloads===0,'sole original stdout custody and no archive repetition');
  return {schema:'p196-loop-cut-original-first-official-metadata-validation-v1',status:'PASS_ORIGINAL_OFFICIAL_EVIDENCE_METADATA',checks,module_count:1,endpoint_count:1,accepted_dependencies:80,closure_modules:81,strict_relative_paths:1331,absolute_import_keys:160,protected_keys:1491,original_compile_protected_keys:1041,inherited_depth_original_keys:1188,restored_paths:1332,original_bodies:22,diagnostic_roles:25,kernel_seconds:kernel.seconds,audit_seconds:audit.seconds,ordered_axiom_audit:inv.ordered_axiom_audit,compile_to_strict_key_mappings:mappings,actual_new_official_replays:1,actual_new_endpoint_audits:1,source_recompiles:0,accepted_import_replays:0,validator_proof_calls:0,archive_scans:0,artifact_downloads:0,global_P196_status:'UNRESOLVED'};
}
