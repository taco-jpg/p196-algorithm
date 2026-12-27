function(S,F,H,I,U) {
  const {clone,need,raw,oldRaw,json,rename}=U,C=S.constants,N=S.counts;
  need(S.completed_stages.includes("D_CURRENT_PLAN_AND_CONSUMER_CONTRACT"),"Plan first");
  need(!S.completed_stages.includes("E_CURRENT_DELTA_COMPARISONS"),"No comparison replay");
  const newly=[];
  const test=(id,pass,evidence)=>{need(!S.checks.some(r=>r.id===id),"Unique new comparison");const r={id,pass:!!pass,evidence};S.checks.push(r);newly.push(r);};
  const pinEqual=(a,b)=>a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
  const coord=raw("run_first_compile.py"),guard=raw("require_actual_dependencies.py"),restorer=raw("restore_inputs.py"),
    harness=raw("compile_source/harness/compile_new_module.py"),installer=raw("install_new_source.py"),official=raw("official/run_same_object.py");
  test("new_emitted_Lean_is_exact_accepted_source",pinEqual(S.mapping["compile_source/NativeSeededEdgeTrace.lean.txt"],I.source.pin),
    {emitted:S.mapping["compile_source/NativeSeededEdgeTrace.lean.txt"],source_commit:C.source_commit,compiler_invocations:0});
  test("new_plan_resources_remain_fixed",
    S.plan.first_timeout_seconds===60&&S.plan.official_timeout_per_step===60&&S.plan.address_space_limit_bytes===8589934592&&
    S.plan.lean_threads===1&&S.plan.stack_kib===262144&&S.plan.warning_as_error===true,
    {compile_seconds:60,official_step_seconds:60,address_space_limit:8589934592,threads:1,stack_kib:262144});
  const nulls=["actual_source_commit","actual_run_id","actual_job_id","actual_attempt","actual_log","actual_archive","actual_object",
    "actual_compile_receipt","actual_kernel_receipt","actual_imported_axiom_receipt","actual_full_acceptance",
    "independent_hosted_review","independent_decoder_review","actual_predecode_binding"];
  test("new_target_actual_slots_remain_unbound",nulls.every(k=>S.plan[k]===null)&&
    S.plan.full_kernel_acceptance===false&&S.plan.native_enablement===false&&S.plan.execution_authorized===false,
    {null_fields:nulls,P196:S.plan.P196});
  test("new_current_coordinator_plan_and_status_agree",
    coord.includes("PLAN_SHA = '"+S.plan_pin.sha256+"'")&&coord.includes("plan['status'] == '"+S.plan.status+"'")&&
    coord.includes("MODULE = '"+C.module+"'")&&coord.includes("PROTECTED_COUNT = int('"+N.protected_paths+"')"),
    {plan:S.plan_pin,status:S.plan.status,protected_count:N.protected_paths});
  test("new_current_coordinator_source_and_peer_literals_agree",
    coord.includes("plan['source_api_review_sha256'] == '"+S.api_pin.sha256+"'")&&
    coord.includes("plan['source_sha256'] == '"+S.source_pin.sha256+"'")&&
    coord.split(", "+S.source_pin.bytes+")").length-1===3&&
    coord.split("['source_bytes'] == "+S.source_pin.bytes).length-1===2&&
    !coord.includes(F.source_pin.sha256)&&!coord.includes(F.api_pin.sha256)&&!/\b6464\b/.test(coord),
    {source:S.source_pin,peer:S.api_pin,exact_size_consumers:5});
  const dependencyStatus="PASS_EXACT_ACCEPTED_CONSTRUCTOR_AND_FINITE_TRACE_FULL_SEEDED_EDGE_IMPORT_BINDING";
  test("new_current_dependency_status_selector_agrees",
    guard.includes("'status':'"+dependencyStatus+"'")&&coord.includes("dependency_readback['status'] == '"+dependencyStatus+"'"),
    {status:dependencyStatus,guard:S.guard_pin,coordinator:S.coordinator_pin});
  test("new_guard_uses_actual_string_API_gate",
    guard.includes("type(api['compile_gate']) is str")&&guard.includes("api['compile_gate'] == SOURCE_API_GATE")&&
    !guard.includes("api['compile_gate']['imports']")&&
    guard.includes("'Root_consumer_passes'] == 19")&&guard.includes("'current_passes'] == 172"),
    {compile_gate_type:typeof I.source_API_peer.data.compile_gate,adopted_peer_checks:172,adopted_Root_checks:19,replays:0});
  test("new_guard_direct_FULLs_and_order_are_explicit",
    guard.includes('DIRECT = '+U.py(C.direct))&&S.fulls.length===2&&S.fulls.every(d=>d.genuine_full===true)&&
    S.fulls[0].commit===C.constructor_FULL_commit&&S.fulls[1].commit===S.FiniteTrace_FULL.commit,
    {fulls:S.fulls.map(d=>({module:d.module,commit:d.commit,sha256:d.sha256})),source_order:C.direct});
  test("new_guard_inherited_scope_is_explicitly_historical",
    guard.includes("donor_plan['accepted_dependencies'] == 38")&&guard.includes("len(old_paths) == 111")&&
    guard.includes("len(old_index['entries']) == 79")&&guard.includes("len(by_name) == len(inventory['modules']) == 40"),
    {old_imports:38,old_paths:111,old_checkout:79,current_imports:40});
  test("new_installer_contract_and_source_literals_agree",
    installer.includes(S.contract_pin.sha256)&&installer.includes(S.source_pin.sha256)&&installer.includes(C.source_commit)&&
    installer.includes("contract['protected_paths']=="+N.protected_paths)&&
    installer.includes("FROZEN_REVIEWED_SEEDED_EDGE_TRACE_SOURCE_ALL_IMPORTS_FULL"),
    {contract:S.contract_pin,source:S.source_pin});
  test("new_installer_retains_exact_pre_restored_peer_reuse",
    installer.includes("if dst==D/'source_api_review.json':")&&
    installer.includes("assert dst.is_file() and not dst.is_symlink() and dst.read_bytes()==raw"),
    {reason:"Fresh runtime source/API peer is already a protected restored input; exact reuse cannot overwrite it."});
  test("new_harness_import_and_protection_literals_agree",
    harness.includes('data["accepted_dependency_modules"]!=40')&&harness.includes('data["target_closure_modules"]!=41')&&
    harness.split("!=80").length-1===2&&harness.split("!="+N.protected_paths).length-1===2&&
    harness.includes(S.accepted_pin.sha256)&&harness.includes(S.inputs_pin.sha256),
    {imports:40,physical_imports:80,protected_paths:N.protected_paths});
  test("new_harness_invocation_strict_resources_unchanged",
    harness.includes('"virtual_memory_limit_bytes":8*1024**3')&&harness.includes('"-j1"')&&
    harness.includes('"-DwarningAsError=true"')&&S.plan.compiler_command.join(" ").endsWith("--seconds 60 --stack-kib 262144"),
    {command:S.plan.compiler_command,compiler_calls:0});
  test("new_restorer_current_index_and_requirements_literals_agree",
    restorer.includes("REQUIREMENTS_SHA = '"+S.requirements_pin.sha256+"'")&&
    restorer.includes("ORIGINAL_REQUIREMENTS_SHA = '"+S.requirements_pin.sha256+"'")&&
    restorer.includes("CHECKOUT_INDEX_SHA = '"+S.index_pin.sha256+"'")&&
    restorer.includes("CHECKOUT_INDEX_BYTES = "+S.index_pin.bytes)&&restorer.includes("CHECKOUT_TREE = '"+S.index.git_tree+"'"),
    {requirements:S.requirements_pin,index:S.index_pin,computed_tree:S.index.git_tree});
  test("new_restorer_literal_checkout_count_total_max_agree",
    restorer.includes("len(index['entries']) == "+N.checkout_payloads)&&
    restorer.includes("index['entry_count'] == "+N.checkout_payloads)&&
    restorer.includes("index['total_payload_bytes'] == "+N.checkout_bytes)&&
    restorer.includes("index['maximum_payload_bytes'] == "+N.checkout_maximum),
    {checkout:N.checkout_payloads,total_bytes:N.checkout_bytes,maximum_bytes:N.checkout_maximum});
  test("new_restorer_import_and_protection_literals_agree",
    restorer.includes("int('"+N.protected_paths+"')")&&restorer.includes("int('"+N.distinct_payloads+"')")&&
    restorer.includes("'source_object_import_pairs': 40")&&restorer.includes("['target_closure'] == 41"),
    {protected_paths:N.protected_paths,locators:N.distinct_payloads,imports:40,closure:41});
  test("new_official_wrapper_current_object_scope_and_counts",
    official.includes("SOURCE_SHA = '"+S.source_pin.sha256+"'")&&official.includes("SOURCE_BYTES = "+S.source_pin.bytes)&&
    official.includes("len(original) == "+N.compile_protections)&&official.includes("len(before) == "+N.official_protections)&&
    official.includes("'"+S.plan.required_review_status+"'")&&official.includes("len(closure) == 41"),
    {source:S.source_pin,compile_protections:N.compile_protections,official_protections:N.official_protections,closure:41});
  test("new_official_helper_is_exact_accepted_alias",pinEqual(S.mapping["official/replay_owned_module.py"],F.mapping["official/replay_owned_module.py"]),
    {helper:S.mapping["official/replay_owned_module.py"],old_helper_invocations:0});
  const descriptors=[...Object.values(S.donor_descriptors),...S.fulls,
    {path:"compile_source/independent_source_API_review.json",...S.api_pin},
    {path:"reference/current_Root_source_API_adoption.json",...S.Root_API_pin},
    {path:"reference/dependency_union.json",...I.dependency_union.pin}];
  const descriptorCoverage=descriptors.map(d=>({path:d.path,expected:{bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob},
    current:S.mapping[d.path]??null,pass:pinEqual(S.mapping[d.path],d)}));
  for(const row of descriptorCoverage)test("new_guard_input_path_"+row.path,row.pass,row);
  for(const row of S.plan.compile_source_files)test("new_compile_input_path_"+row.path,
    S.mapping["compile_source/"+row.path]?.bytes===row.bytes&&S.mapping["compile_source/"+row.path]?.sha256===row.sha256,row);
  const oldCoverage=JSON.parse(oldRaw("metadata/finite_trace_consumer_path_coverage.json"));
  const literalCoverage=oldCoverage.literal_consumers.map(row=>{
    const path=rename(row.path),activation=["dispatch.json","independent_hosted_review.json"].includes(path),
      output=path==="execution_evidence",directory=row.kind==="EXACT_SOURCE_DIRECTORY";
    const children=Object.keys(S.mapping).filter(p=>p.startsWith(path+"/"));
    return {...clone(row),path,kind:activation?"ROOT_ACTIVATION_CONTROL":output?"RUNTIME_OUTPUT_REQUIRING_ABSENCE":directory?"CURRENT_PACKAGE_DIRECTORY":"CURRENT_PACKAGE_FILE",
      pass:activation?true:output?!S.mapping[path]&&!children.length:directory?children.length>0:!!S.mapping[path],identity:S.mapping[path]??null};
  });
  test("new_literal_consumer_path_delta_has_no_missing_current_inputs",literalCoverage.every(x=>x.pass),
    {literal_consumers:literalCoverage.length,missing:literalCoverage.filter(x=>!x.pass),old_predicates_replayed:0});
  const origins=[];
  for(const content of Object.values(F.requirements.contents)){
    if(!content.package_path)continue;
    const pp=content.package_path,live=S.mapping[pp],expected={bytes:content.bytes,sha256:content.sha256,git_blob:content.blob};
    if(pinEqual(live,expected))continue;
    const hp="history/accepted_finite_trace_operations/"+pp;
    origins.push({historical_origin_package_path:pp,exact_history_alias:hp,expected,actual:S.mapping[hp]??null,
      effective_current_transport:"checkout_payloads/"+content.sha256,
      pass:pinEqual(S.mapping[hp],expected)&&pinEqual(S.mapping["checkout_payloads/"+content.sha256],expected)});
  }
  test("new_overwritten_donor_origin_labels_have_exact_history_and_checkout_aliases",origins.every(x=>x.pass),
    {changed_origin_count:origins.length,records:origins,old_locator_text_unchanged:true});
  const currentCheckout=S.entries.map(x=>({path:"checkout_payloads/"+x.sha256,pass:pinEqual(S.mapping["checkout_payloads/"+x.sha256],x)}));
  test("new_current_checkout_entries_all_have_exact_package_aliases",currentCheckout.every(x=>x.pass),
    {entry_count:currentCheckout.length,missing:currentCheckout.filter(x=>!x.pass)});
  const freshAdditions=S.additions.map(x=>({path:x.package_path,pass:S.mapping[x.package_path]?.bytes===x.row.bytes&&S.mapping[x.package_path]?.sha256===x.row.sha256}));
  test("new_addition_package_aliases_are_exact",freshAdditions.every(x=>x.pass),{additions:freshAdditions});
  const parent=JSON.parse(raw("history/parent_source_inventory.json"));
  test("new_seven_external_source_paths_bound_to_actual_source_commit",
    parent.commit===C.source_commit&&parent.prefix===C.source_prefix&&parent.files.length===7&&
    parent.files.every(row=>pinEqual(S.mapping["reference/current_source/"+row.path],row))&&
    S.plan.parent_source_inventory_sha256===S.mapping["history/parent_source_inventory.json"].sha256,
    {commit:C.source_commit,prefix:C.source_prefix,files:parent.files});
  const workflow=raw("workflow.yml.draft");
  test("new_workflow_owned_branch_package_and_permissions_agree",
    workflow.includes(C.branch)&&workflow.includes(C.prefix)&&workflow.includes("contents: read")&&workflow.includes("actions: read")&&
    !workflow.includes(F.branch)&&!workflow.includes(F.prefix),
    {branch:C.branch,workflow:C.workflow,package:C.prefix,ref_calls:0});
  const decoder=raw("owned_decoder/decode_owned_original.js"),producer=raw("print_retained_diagnostics.py");
  const oldDecoder=oldRaw("owned_decoder/decode_owned_original.js"),oldFunction="function decodeNativeFiniteTraceLabelAgreementOwnedCompileAndOfficialDiagnostics(";
  const newFunction="function decodeNativeSeededEdgeTraceOwnedCompileAndOfficialDiagnostics(";
  test("new_decoder_retains_all_pre_entry_byte_helpers_exactly",
    decoder.slice(0,decoder.indexOf(newFunction))===oldDecoder.slice(0,oldDecoder.indexOf(oldFunction)),
    {source:S.mapping["owned_decoder/decode_owned_original.js"],decoder_or_fixture_invocations:0});
  test("new_decoder_and_producer_protocol_names_agree",
    decoder.includes(S.decoder_contract.protocol)&&producer.includes(S.decoder_contract.protocol)&&
    decoder.includes(newFunction)&&S.decoder_contract.role_count===37,
    {protocol:S.decoder_contract.protocol,roles:37});
  test("new_diagnostic_budgets_unchanged",
    S.decoder_contract.maximum_original_utf8_bytes===67108864&&S.decoder_contract.maximum_file_bytes===4194304&&
    S.decoder_contract.maximum_total_bytes===16777216&&S.decoder_contract.chunk_bytes===3072,
    {whole_original:67108864,file:4194304,total:16777216,chunk:3072});
  test("new_decoder_actual_slots_remain_null",
    ["actual_provider_workspace","actual_source_commit","actual_run_id","actual_job_id","actual_attempt","actual_log_sha256","actual_log_bytes","actual_original_binding_review","independent_decoder_source_review","current_operations_commit"].every(k=>S.decoder_contract[k]===null),
    {source_review_pending:true,actual_original_binding_pending:true,decoder_invocations:0});
  S.coverage={schema:"p196-seeded-edge-trace-current-consumer-path-coverage-v1",literal_consumers:literalCoverage,
    dynamic_guard_descriptors:descriptorCoverage,external_parent_source_paths:parent.files,
    current_missing_paths:[...literalCoverage.filter(x=>!x.pass).map(x=>x.path),...descriptorCoverage.filter(x=>!x.pass).map(x=>x.path)],
    inherited_content_origin_labels:origins,activation_added_package_paths:["dispatch.json","independent_hosted_review.json"],
    external_workflow:C.workflow,runtime_outputs_requiring_absence:[{path:"execution_evidence",preexisting_source_alias_forbidden:true}],
    old_comparisons_replayed:0,actual_runtime_paths_are_not_fabricated:true};
  S.coverage_pin=json("metadata/seeded_consumer_path_coverage.json",S.coverage);
  S.counts_pin=json("metadata/seeded_derived_counts.json",{schema:"p196-seeded-edge-trace-derived-counts-v1",...N,
    inherited:F.counts,computed_checkout_tree:S.index.git_tree,actual_checkout_tree_publication:null,source_only:true,proof_calls:0});
  S.completed_stages.push("E_CURRENT_DELTA_COMPARISONS");
  const failed=newly.filter(x=>!x.pass);S.preparation_complete=failed.length===0;
  return {new_comparisons:newly.length,new_passes:newly.length-failed.length,new_failures:failed,
    total_comparisons:S.checks.length,coverage:S.coverage_pin,preparation_complete:S.preparation_complete};
}
