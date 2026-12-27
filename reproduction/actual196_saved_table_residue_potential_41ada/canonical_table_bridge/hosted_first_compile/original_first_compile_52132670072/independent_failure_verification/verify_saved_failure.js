function verifyCanonicalBridgeSavedFailure(inputs) {
  const {manifest, decoded, receipt, invocation, installation, dependencies, coordinator, sourcePin, logPin, log, execution, inventory, endpointPlan, plan, pins} = inputs;
  const records=[];
  const canonical=v=>Array.isArray(v)?v.map(canonical):(v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])])):v);
  const eq=(name,actual,expected)=>{records.push({name,actual,expected,pass:JSON.stringify(canonical(actual))===JSON.stringify(canonical(expected))});};
  const ok=(name,actual)=>eq(name,actual,true);
  eq("actual_source_commit",manifest.actual.source_commit,"87649ae477c3f381ab0461b290ea3f221858ffe4");
  eq("actual_run_job_attempt",[manifest.actual.run_id,manifest.actual.job_id,manifest.actual.run_attempt],[52132670072,161202952564,1]);
  eq("old_intake_closed",[manifest.original_requests,manifest.decoder_invocations,manifest.archive_requests,manifest.original_and_decoder_permanently_closed],[1,1,0,true]);
  eq("saved_raw_counts",[manifest.records,manifest.exported_files,manifest.frames],[37,21,125]);
  eq("decoded_record_count",decoded.records.length,37);
  eq("decoded_export_count",decoded.files.length,21);
  eq("compiler_status",receipt.status,"COMPILER_ERROR");
  eq("compiler_returncode",receipt.returncode,1);
  eq("target_module",receipt.module,"P196.FoldedDFAMonitor.NativeRefinements.SavedTableCanonicalPath0001");
  eq("source_snapshot_matches_manifest",sourcePin,{bytes:13142,sha256:"3ab377c66231bf2b8c9cbdbdd4e15442a78b988552078b164489e5c5c2eef46b",git_blob:"34c916e1de5f0b4953a304a9569e700cc7318857"});
  eq("receipt_source_identity",receipt.source_sha256,sourcePin.sha256);
  eq("invocation_source_identity",invocation.source_sha256,sourcePin.sha256);
  eq("installation_source_identity",installation.source_sha256,sourcePin.sha256);
  eq("receipt_log_identity",receipt.compiler_log_sha256,logPin.sha256);
  eq("invocation_target_actual",[invocation.source_commit,invocation.run_id],["87649ae477c3f381ab0461b290ea3f221858ffe4",52132670072]);
  eq("installed_receipt_link",invocation.installation_receipt_sha256,pins.installation.sha256);
  eq("current_harness_links",[receipt.harness_sha256,invocation.harness_sha256,installation.harness_sha256],[plan.harness_sha256,plan.harness_sha256,plan.harness_sha256]);
  eq("compiler_command",receipt.command,[
    "/workspace/scratch/41adaf5a294f/anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean",
    "-j1","-s262144","-DwarningAsError=true","-o",
    "/tmp/p196_saved_table_canonical_path_0001_first_compile_staging/SavedTableCanonicalPath0001/attempt_0001/module.olean",
    "/workspace/scratch/41adaf5a294f/anchored_successor_normalization/native/lean/P196/FoldedDFAMonitor/NativeRefinements/SavedTableCanonicalPath0001.lean"
  ]);
  eq("limits",[receipt.timeout_seconds,receipt.virtual_memory_limit_bytes],[120,8589934592]);
  ok("ordinary_elapsed_within_limit",typeof receipt.wall_seconds==="number"&&receipt.wall_seconds>0&&receipt.wall_seconds<receipt.timeout_seconds);
  ok("rss_within_limit",Number.isInteger(receipt.max_rss_kib)&&receipt.max_rss_kib>0&&receipt.max_rss_kib*1024<receipt.virtual_memory_limit_bytes);
  eq("no_prior_import_build_or_official",[receipt.old_import_build,receipt.official_replay],[false,false]);
  eq("coordinator_observed_stages",[coordinator.phase,coordinator.compile_helper_invocations,coordinator.official_helper_invocations],["GENUINE_COMPILE_RECEIPT_READBACK",1,0]);
  eq("invocation_stage_counts",[invocation.compile_helper_invocations,invocation.old_import_compiles,invocation.old_proof_replays,invocation.official_replays],[1,0,0,0]);
  eq("current_import_closure",[dependencies.accepted_dependency_modules,dependencies.complete_target_closure],[14,15]);
  eq("frozen_inventory_closure",[inventory.accepted_dependency_modules,inventory.prospective_total_module_closure,inventory.modules.length],[14,15,14]);
  for(const row of inventory.modules)eq("actual_accepted_pair."+row.module,dependencies.accepted_module_pins[row.module],{source:row.source_sha256,object:row.object_sha256});
  eq("exact_accepted_module_names",Object.keys(dependencies.accepted_module_pins).sort(),inventory.modules.map(x=>x.module).sort());
  eq("prior_protection_count",execution.protected_files.length,40);
  const expectedPrior=Object.fromEntries(execution.protected_files.map(x=>[x.path,x.sha256]));
  eq("invocation_prior_protections",invocation.prior_protected_files,expectedPrior);
  const expectedCompile={...expectedPrior,[receipt.command[receipt.command.length-1]]:sourcePin.sha256};
  eq("compile_protection_count",Object.keys(receipt.protected_inputs_before).length,41);
  eq("compile_before_exact_current_fixture",receipt.protected_inputs_before,expectedCompile);
  eq("compile_after_exact_current_fixture",receipt.protected_inputs_after,expectedCompile);
  eq("compile_protection_flag",receipt.protected_inputs_unchanged,true);
  eq("installation_prior_unchanged",[installation.old_protected_rows,installation.old_protected_inputs_unchanged],[40,true]);
  eq("installation_no_old_calls",[installation.old_import_compiles,installation.old_import_replays,installation.compiler_calls,installation.checker_calls],[0,0,0,0]);
  const byRole=Object.fromEntries(decoded.records.map(x=>[x.role,x]));
  for(const role of ["compiler_stage_object","compiled_only_report","compile_completion","official_wrapper_log","official_invocation","official_helper_receipt","official_kernel_log","imported_axiom_log","separate_kernel_receipt","separate_axiom_receipt","official_report","completion"])eq("not_observed."+role,byRole[role]?.status,"ABSENT_FROM_THIS_EXECUTION");
  for(const role of ["compiler_stage_log","compiler_stage_receipt","compiler_stage_source_snapshot"])eq("saved_exact_raw."+role,byRole[role]?.status,"EXACT_RAW_BYTES");
  eq("four_ordered_endpoint_plan",endpointPlan.endpoints.map(x=>x.name),["saved_edges_are_canonical","saved_terminals_are_canonical","completed_path_canonical","completed_path_mod9_canonical"]);
  ok("fatal_unnecessary_simpa_observed",log.includes(":128:2: error: try 'simp' instead of 'simpa'"));
  ok("dependent_Fin_mismatch_observed",log.includes(":169:6: error: type mismatch")&&log.includes("Fin (FinitePrefixCertificate.width"));
  ok("unavailable_sum_append_observed",log.includes(":295:14: error: unknown constant 'List.sum_append'"));
  ok("sum_goal_mismatch_observed",log.includes(":295:2: error: type mismatch"));
  const printed=[...log.matchAll(/'([^']+)' (does not depend on any axioms|depends on axioms: \[([\s\S]*?)\])/g)].map(m=>({endpoint:m[1],axioms:m[2].startsWith("does")?[]:m[3].split(",").map(x=>x.trim())}));
  eq("printed_endpoint_order",printed.map(x=>x.endpoint),endpointPlan.endpoints.map(x=>x.qualified_name));
  eq("failed_compile_printed_axioms",printed.map(x=>x.axioms),[[],[],["propext","sorryAx","Quot.sound"],["propext","sorryAx","Quot.sound"]]);
  const failed=records.filter(x=>!x.pass).length;
  return {
    schema:"p196.independent.canonical_bridge.saved_failure_verification.v1",
    status:failed===0?"VERIFIED_ORIGINAL_COMPILER_ERROR_THREE_SOURCE_SITES_NO_OBJECT":"FAIL_SAVED_FAILURE_BINDING",
    actual:manifest.actual,
    original_custody_commit:"f42bcedd7c4d9bb4a6f30b97b968c13b3fdbe911",
    original_custody_tree:"352400b7a6ab1c13f378dfc6823e27077e164bee",
    exact_inputs:pins,
    checks_passed:records.length-failed,checks_failed:failed,records,
    compiler:{status:receipt.status,returncode:receipt.returncode,wall_seconds:receipt.wall_seconds,max_rss_kib:receipt.max_rss_kib,timeout_seconds:receipt.timeout_seconds,memory_bytes:receipt.virtual_memory_limit_bytes},
    source_sites:[
      {line:128,classification:"UNNECESSARY_SIMPA_FATAL_WARNING",action:"Direct simp proof; unchanged fatal-warning policy"},
      {line:169,classification:"DEPENDENT_FIN_INDEX_NORMALIZATION",action:"Explicit target unfold and half-width/center rewrites"},
      {line:295,classification:"UNAVAILABLE_LIST_SUM_APPEND_API",action:"Local Nat-list induction for the exact optional terminal append"}
    ],
    accepted_target_endpoints:0,
    compile_object:null,
    compile_helper_invocations:1,
    official_helper_invocations:0,
    all_41_current_compile_protections_unchanged:true,
    accepted_imports:14,target_closure:15,
    printed_axiom_reports:printed,
    error_generated_sorryAx_rejected:true,
    previous_source_not_eligible_for_unchanged_retry:true,
    original_requests:1,decoder_invocations:1,archive_requests:0,intake_permanently_closed:true,
    reviewer_calls:{original:0,archive:0,decoder:0,compiler:0,kernel:0,old_proof:0,ref:0},
    full_kernel_acceptance:false,P196:"UNRESOLVED"
  };
}
