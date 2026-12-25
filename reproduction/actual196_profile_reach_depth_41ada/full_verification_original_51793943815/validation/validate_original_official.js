function validateOriginalDepthOfficial(input,hashText) {
  let checks=0;function check(ok,label){checks++;if(!ok)throw Error(label);}
  function equal(a,b){if(a===b)return true;if(!a||!b||typeof a!=="object"||typeof b!=="object"||Array.isArray(a)!==Array.isArray(b))return false;const ka=Object.keys(a).sort(),kb=Object.keys(b).sort();return ka.length===kb.length&&ka.every((k,i)=>k===kb[i]&&equal(a[k],b[k]));}
  const root="/workspace/scratch/41adaf5a294f", module="P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileReachDepth";
  const files=input.files,plan=JSON.parse(files.actual_official_plan.utf8),inv=JSON.parse(files.official_invocation.utf8),off=JSON.parse(files.official_stage_receipt.utf8),report=JSON.parse(files.official_execution_report.utf8);
  const compile=JSON.parse(input.original_compile),compiledReport=JSON.parse(input.original_compiled_report),review=input.root_review,dispatch=input.dispatch;
  const target=plan.modules[0],endpoints=target.endpoints.map(x=>target.namespace+"."+x);
  for(const [role,f] of Object.entries(files)){
    check(f.utf8!==null,"original UTF8 role "+role);
    const h=hashText(f.utf8);check(h.sha256===f.sha256&&h.bytes===f.bytes,"original raw identity "+role);
    check(input.raw_pins[role].sha256===f.sha256&&input.raw_pins[role].bytes===f.bytes,"published raw pin "+role);
  }
  check(Object.keys(files).length===22&&input.records.length===25,"original diagnostic cardinality");
  check(input.run.id===51793943815&&input.run.head_sha==="3e69353109207cf81c855fe71b245d38320d8525"&&input.run.run_attempt===1&&input.run.status==="completed"&&input.run.conclusion==="success","original provider run");
  check(input.job.id===160121500570&&input.job.run_id===input.run.id&&input.job.head_sha===input.run.head_sha&&input.job.conclusion==="success","original provider job");
  check(input.artifact.workflow_run.id===input.run.id&&input.artifact.workflow_run.head_sha===input.run.head_sha&&!input.artifact.expired,"original retained artifact metadata");
  check(review.status==="PASS_PROFILE_REACH_DEPTH_FIRST_REPLAY_SOURCE_REVIEW"&&review.module===module,"Root execution review");
  check(hashText(input.root_review_raw).sha256===input.activation.root_review_sha256&&dispatch.independent_review_sha256===input.activation.root_review_sha256,"review raw binding");
  check(hashText(input.dispatch_raw).sha256===input.activation.dispatch_sha256&&dispatch.expected_parent===input.activation.parent,"dispatch raw binding");
  check(plan.module_count===1&&plan.endpoint_count===8&&plan.modules.length===1&&target.module===module,"exact new target");
  check(target.source_sha256===review.source_sha256&&target.object_sha256===review.object_sha256&&target.object_bytes===649728,"same accepted target source/object");
  check(hashText(files.actual_official_plan.utf8).sha256===review.plan_sha256&&inv.plan_sha256===review.plan_sha256&&report.official_plan_sha256===review.plan_sha256,"actual frozen plan");
  for(const k of ["wrapper_sha256","helper_sha256"]){check(inv[k]===review[k]&&report[k]===review[k]&&dispatch[k]===review[k],"same frozen "+k);}
  check(review.helper_sha256==="6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c","unchanged official helper");
  check(compile.status==="COMPILER_SUCCESS"&&compile.returncode===0&&compile.module===module,"actual original compile");
  check(hashText(input.original_compile).sha256===target.compile_receipt_sha256&&target.compile_receipt_sha256===review.compile_receipt_sha256,"original compile receipt hash");
  check(hashText(input.original_compiled_report).sha256===report.original_compiled_report_sha256&&report.original_compile_receipt_sha256===target.compile_receipt_sha256,"original compiled report binding");
  check(compile.source_sha256===target.source_sha256&&compile.object_sha256===target.object_sha256&&compile.object_bytes===target.object_bytes,"original object identity");
  check(compile.compiler_sha256===plan.compiler_sha256&&compile.harness_sha256===review.harness_sha256,"original compiler and harness");
  check(compile.official_replay===false&&compile.old_import_build===false,"original compile scope");
  check(compile.protected_inputs_unchanged===true&&equal(compile.protected_inputs_before,compile.protected_inputs_after),"original compile protection preserved");
  check(Object.keys(compile.protected_inputs_before).length===820,"original compile map count");
  check(compile.compiler_log_sha256===hashText(input.original_compiler_log).sha256&&target.compile_log_sha256===compile.compiler_log_sha256,"original compile log");
  check(hashText(input.original_source_snapshot).sha256===target.source_sha256,"original source snapshot");
  check(Object.keys(plan.files).length===1030&&plan.accepted_import_module_count===79,"strict plan file/import scope");
  for(const [p,h] of Object.entries(compile.protected_inputs_before)){
    check(p.startsWith(root+"/"),"exact original compile root "+p);
    const rel=p.slice(root.length+1);check(plan.files[rel]?.sha256===h,"original compile expectation in strict plan "+rel);
  }
  const closure=plan.closures.ProfileReachDepth;
  check(Object.keys(closure).length===80&&Object.keys(plan.accepted_module_pins).length===79,"80-module closure");
  check(equal(off.before,closure)&&equal(off.after,closure)&&equal(inv.expected_closure,closure)&&equal(report.complete_closure,closure),"four exact closure snapshots");
  check(equal(closure[module],{source:target.source_sha256,object:target.object_sha256}),"same target in kernel closure");
  const expectedProtection={};
  for(const [p,r] of Object.entries(plan.files)){
    check(!p.startsWith("/")&&!p.split("/").includes(".."),"exact relative plan key "+p);
    expectedProtection[p]=r.sha256;
  }
  for(const [m,pin] of Object.entries(plan.accepted_module_pins)){
    check(m!==module&&equal(pin,closure[m]),"accepted import exact identity "+m);
    for(const [extension,kind] of [["lean","source"],["olean","object"]]){
      const absolute=root+"/anchored_successor_normalization/native/lean/"+m.replaceAll(".","/")+"."+extension;
      check(!Object.hasOwn(expectedProtection,absolute),"distinct absolute import key");
      expectedProtection[absolute]=pin[kind];
      check(compile.protected_inputs_before[absolute]===pin[kind],"actual compile-time import "+absolute);
    }
  }
  check(Object.keys(expectedProtection).length===1188,"exact official key count");
  check(equal(inv.protected_before,expectedProtection)&&equal(inv.protected_after,expectedProtection),"all exact 1188 protection keys and values");
  const restored=JSON.parse(files.restored_inputs.utf8);
  check(restored.status==="EXACT_1030_SOURCE_BOUND_INPUTS_RESTORED"&&restored.source_object_import_pairs===79,"exact byte restoration");
  check(Object.keys(restored.restored_files).length===1030&&restored.p196_compilations===0&&restored.p196_replays===0,"restoration scope");
  for(const [p,r] of Object.entries(plan.files))check(restored.restored_files[root+"/"+p]===r.sha256,"restored strict input "+p);
  check(files.original_runtime_ready.sha256==="f7dade2d0662ac6b3b7f7aefeb21dd85779fbb48e6050d834801431e5200213a","original READY unchanged");
  check(files.new_runtime_ready.path===root+"/profile_reach_depth/compile_repair_0001/hosted_official_runtime/NATIVE_RUNTIME_READY.json"&&files.new_runtime_ready.path!==files.original_runtime_ready.path,"isolated new runtime READY");
  check(off.status==="PASS"&&inv.status==="PASS"&&off.module===module&&inv.module===module,"original official PASS receipts");
  check(off.source_recompile===false&&inv.source_recompile===false&&inv.accepted_import_replays===0&&inv.official_replays===1&&inv.fresh_endpoint_audits===8,"sole original proof scope");
  check(off.compiler_sha256===plan.compiler_sha256&&off.checker_sha256===plan.checker_sha256,"original tool pins");
  check(off.address_space_limit_bytes===8589934592&&off.timeout_per_step===1200&&plan.address_space_limit_bytes===8589934592&&plan.per_step_seconds===1200,"original 8GiB/1200s bounds");
  check(equal(off.endpoints,endpoints)&&equal(review.endpoints,endpoints),"ordered original endpoints");
  check(off.steps.length===2&&off.steps.every(s=>s.returncode===0),"exact two successful original stages");
  const kernel=off.steps[0],audit=off.steps[1],queryPath=files.imported_axiom_source.path;
  check(kernel.stage==="official_kernel_replay"&&equal(kernel.command,[root+"/anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker","--verbose",module]),"exact original kernel command");
  check(audit.stage==="imported_axiom_audit"&&equal(audit.command,[root+"/anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean","-j1","-s65536","-DwarningAsError=true",queryPath]),"exact original audit command");
  check(kernel.log_sha256===files.official_kernel_log.sha256&&audit.log_sha256===files.imported_axiom_log.sha256,"original stage log hashes");
  check(files.official_kernel_log.utf8==="replaying "+module+"\n","exact original kernel output");
  const queryLines=files.imported_axiom_source.utf8.split("\n");
  check(queryLines.length===10&&queryLines[0]==="import "+module&&queryLines[9]==="","complete original query structure");
  for(let i=0;i<8;i++)check(queryLines[i+1]==="#print axioms "+endpoints[i],"original query endpoint "+i);
  const parsed=[...files.imported_axiom_log.utf8.matchAll(/'([^']+)' depends on axioms: \[([^\]]*)\]/g)].map(m=>({name:m[1],axioms:m[2].split(",").map(x=>x.trim()).filter(Boolean)}));
  check(parsed.length===8,"eight original audit records");
  const reconstructedAudit={};
  for(let i=0;i<8;i++){
    const p=parsed[i];check(p.name===endpoints[i],"ordered audit name "+i);
    check(equal(p.axioms,i===0?["propext","Quot.sound"]:["propext","Classical.choice","Quot.sound"]),"actual standard axioms "+i);
    reconstructedAudit[p.name]=p.axioms;
  }
  check(equal(inv.ordered_axiom_audit,reconstructedAudit)&&equal(report.fresh_ordered_audits,reconstructedAudit),"two original audit summaries");
  check(report.status==="FULL_KERNEL_PASS_ONE_MODULE_EIGHT_ENDPOINTS"&&report.module===module&&report.module_count===1&&report.endpoint_count===8,"actual hosted report");
  check(report.source_commit===input.run.head_sha&&report.run_id===input.run.id&&report.run_attempt===1,"actual hosted provenance");
  check(report.source_sha256===target.source_sha256&&report.object_sha256===target.object_sha256&&report.object_bytes===649728,"hosted object binding");
  check(report.official_receipt_sha256===files.official_stage_receipt.sha256&&inv.official_receipt_sha256===files.official_stage_receipt.sha256&&report.invocation_sha256===files.official_invocation.sha256,"original receipt links");
  check(report.original_compile_source==="d98d3c17e07e5884e39eb1ad2d441dbc262952c5"&&report.original_compile_run===51782955682&&report.original_compile_artifact===17846894138,"retained original compile provenance");
  check(report.accepted_dependencies===79&&report.target_closure===80&&report.original_protected_paths===819&&report.original_compile_protection_entries===820&&report.official_plan_files===1030&&report.actual_official_protection_entries===1188,"original report counts");
  check(report.same_object_replays===1&&report.source_recompiles===0&&report.old_import_compiles===0&&report.old_proof_replays===0&&report.all_restored_bytes_unchanged===true,"original report preservation");
  const completion=JSON.parse(files.coordinator_completion.utf8);
  check(completion.status===report.status&&completion.official_execution_report_sha256===files.official_execution_report.sha256&&completion.official_receipt_sha256===files.official_stage_receipt.sha256&&completion.invocation_sha256===files.official_invocation.sha256,"original terminal links");
  return {schema:"p196-profile-reach-depth-original-official-metadata-validation-v1",status:"PASS_ORIGINAL_SAME_OBJECT_ONE_MODULE_EIGHT_ENDPOINTS_METADATA",checks,
    run_id:input.run.id,job_id:input.job.id,source_commit:input.run.head_sha,module,module_count:1,endpoint_count:8,accepted_dependencies:79,closure_modules:80,strict_files:1030,compile_protected_keys:820,official_protected_keys:1188,
    raw_official_sha256:files.official_stage_receipt.sha256,raw_invocation_sha256:files.official_invocation.sha256,raw_query_sha256:files.imported_axiom_source.sha256,raw_report_sha256:files.official_execution_report.sha256,
    ordered_axiom_audit:reconstructedAudit,original_replay_seconds:kernel.seconds,original_audit_seconds:audit.seconds,
    original_log_fetches:1,original_decoder_invocations:1,original_receipts_reserialized:false,
    archive_downloads:0,archive_scans:0,compiler_calls:0,checker_calls:0,proof_calls:0,
    independent_acceptance:"ROOT_SEPARATE_REVIEW_REQUIRED",P196:"UNRESOLVED"};
}