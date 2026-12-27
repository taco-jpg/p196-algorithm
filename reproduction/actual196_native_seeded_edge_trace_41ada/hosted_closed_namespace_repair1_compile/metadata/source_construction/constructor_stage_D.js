function(S,F,H,I,U) {
  const {clone,need,check,raw,oldRaw,alias,put,json,rename,derive}=U,C=S.constants,N=S.counts;
  need(S.completed_stages.includes("C_CURRENT_OPERATION_PROGRAMS"),"Program derivation first");
  need(!S.completed_stages.includes("D_CURRENT_PLAN_AND_CONSUMER_CONTRACT"),"No plan replay");
  const plan=clone(F.plan);
  plan.schema="p196-native-seeded-edge-trace-first-compile-and-official-plan-v1";
  plan.status="BOUND_40_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION";
  plan.package=C.prefix;plan.branch=C.branch;plan.workflow_path=C.workflow;plan.module=C.module;
  plan.endpoint_count=2;plan.endpoints=clone(C.endpoints);
  plan.source_sha256=S.source_pin.sha256;plan.source_git_blob=S.source_pin.git_blob;plan.source_bytes=S.source_pin.bytes;
  plan.compile_preparation_commit=C.source_commit;plan.parent_source_prefix=C.source_prefix;
  plan.parent_source_files=S.source_inputs.length;plan.parent_source_inventory_sha256=S.parent_inventory_pin.sha256;
  plan.accepted_dependencies=plan.required_dependencies=40;plan.pending_full_dependencies=0;plan.target_closure=41;
  plan.physical_import_paths=80;plan.protected_paths=N.protected_paths;plan.distinct_payloads=N.distinct_payloads;
  plan.prospective_compile_protection_entries=N.compile_protections;plan.prospective_official_protection_entries=N.official_protections;
  plan.inherited_protected_paths=111;plan.inherited_payload_locators=109;plan.inherited_checkout_payloads=79;
  plan.checkout_payload_count=N.checkout_payloads;plan.checkout_payload_bytes=N.checkout_bytes;
  plan.checkout_payload_tree=S.index.git_tree;plan.checkout_maximum_payload_bytes=N.checkout_maximum;
  plan.source_api_review_commit=C.peer_commit;plan.source_api_review_sha256=S.api_pin.sha256;
  plan.source_preparation_review_sha256=S.api_pin.sha256;
  plan.required_review_status="PASS_NATIVE_SEEDED_EDGE_TRACE_HOSTED_FIRST_COMPILE_AND_OFFICIAL_PACKET";
  plan.required_compile_status="PASS_NATIVE_SEEDED_EDGE_TRACE_FIRST_COMPILE_SOURCE";
  plan.required_decoder_status="PASS_NATIVE_SEEDED_EDGE_TRACE_OWNED_COMPILE_AND_OFFICIAL_STDOUT_DECODER_SOURCE";
  plan.dispatch_schema="p196-native-seeded-edge-trace-first-compile-official-dispatch-v1";
  plan.compiler_command=["python3","-B",C.runtime+"/harness/compile_new_module.py",C.module,
    "--group",C.name,"--seconds","60","--stack-kib","262144"];
  const pins={
    restorer_sha256:S.restorer_pin,installer_sha256:S.installer_pin,requirements_sha256:S.requirements_pin,
    harness_sha256:S.harness_pin,execution_inputs_sha256:S.inputs_pin,workflow_sha256:S.mapping["workflow.yml.draft"],
    dependency_guard_sha256:S.guard_pin,compile_contract_sha256:S.contract_pin,endpoint_plan_sha256:S.endpoint_pin,
    inventory_sha256:S.inventory_pin,accepted_import_receipt_sha256:S.accepted_pin,checkout_payload_index_sha256:S.index_pin,
    checkout_transport_contract_sha256:S.transport_pin,restoration_additions_sha256:S.additions_pin,
    official_wrapper_sha256:S.official_wrapper_pin,official_helper_sha256:S.official_helper_pin,
    stdout_producer_sha256:S.mapping["print_retained_diagnostics.py"],owned_decoder_source_sha256:S.mapping["owned_decoder/decode_owned_original.js"],
    owned_decoder_contract_sha256:S.decoder_contract_pin,expected_official_protection_shape_sha256:S.shape_pin};
  for(const[key,pin]of Object.entries(pins))plan[key]=pin.sha256;
  S.compile_paths=["first_compile_contract.json","harness/compile_new_module.py","harness/endpoint_plan.json",
    "harness/execution_inputs.json","harness/import_inventory.json","independent_source_API_review.json","NativeSeededEdgeTrace.lean.txt"];
  plan.compile_source_files=S.compile_paths.map(path=>{const row=S.mapping["compile_source/"+path];return {path,bytes:row.bytes,sha256:row.sha256};});
  plan.fresh_imported_audit_query="import "+C.module+"\n"+C.endpoints.map(ep=>"#print axioms "+ep+"\n").join("");
  plan.donor_operations={commit:C.donor_commit,tree:C.donor_tree,owned_tree:C.donor_owned_tree,prefix:C.donor_prefix,
    manifest:clone(F.mapping["source_manifest.json"]),plan:clone(F.plan_pin),
    original_imports:38,original_paths:111,original_payloads:109,original_checkout_payloads:79,
    accepted_source_comparisons_adopted_without_replay:406,retained_resolved_author_comparison_failures:1,
    genuine_target_FULL_reused_as_current_import:S.FiniteTrace_FULL};
  plan.source_API_Root_adoption={commit:C.Root_API_commit,...clone(S.Root_API_pin)};
  plan.historical_donor_direct_FULL_fields={
    native_cache_trace_full_acceptance_sha256:plan.native_cache_trace_full_acceptance_sha256,
    native_finite_label_full_acceptance_sha256:plan.native_finite_label_full_acceptance_sha256};
  delete plan.native_cache_trace_full_acceptance_sha256;delete plan.native_finite_label_full_acceptance_sha256;
  plan.constructor_full_acceptance_sha256=S.fulls[0].sha256;
  plan.finite_trace_full_acceptance_sha256=S.fulls[1].sha256;
  plan.source_Root_API_adoption_sha256=S.Root_API_pin.sha256;
  plan.dependency_union_sha256=I.dependency_union.pin.sha256;
  plan.current_source_comparisons_replayed=0;plan.current_source_only=true;
  S.plan=plan;S.plan_pin=json("plan.json",plan);
  S.coordinator_pin=derive("run_first_compile.py",[["__PLAN_SHA256__",S.plan_pin.sha256,1]],
    {baseRaw:raw("run_first_compile.py.template"),basePin:S.coordinator_template_pin,tag:"run_first_compile.py_plan_binding"});
  const coordinator=raw("run_first_compile.py"),start=coordinator.indexOf("\n    bindings = {"),stop=coordinator.indexOf("\n    }\n    for key, value in bindings.items():",start);
  need(start>=0&&stop>start,"Bounded current dispatch map");
  const bindingSource=coordinator.slice(start,stop+6);
  const keys=[...bindingSource.matchAll(/^\s*'([A-Za-z0-9_]+)':/gm)].map(m=>m[1]);
  const bindings={};
  for(const key of keys){
    if(key==="plan_sha256")bindings[key]=S.plan_pin.sha256;
    else if(key==="coordinator_sha256")bindings[key]=S.coordinator_pin.sha256;
    else if(key==="source_manifest_sha256")bindings[key]=null;
    else{need(typeof plan[key]==="string"&&/^[0-9a-f]{64}$/.test(plan[key]),"Current plan digest "+key);bindings[key]=plan[key];}
  }
  S.dispatch_bindings=bindings;S.dispatch_keys=keys;
  const consumed=[...new Set([...coordinator.matchAll(/\breview\['([^']+)'\]/g)].map(m=>m[1]).concat(keys))];
  const dispatch={schema:"p196-native-seeded-edge-trace-dispatch-source-contract-v1",status:"SOURCE_ONLY_NO_ACTIVATION",
    repository:C.repository,branch:C.branch,workflow:C.workflow,package:C.prefix,
    required_schema:plan.dispatch_schema,required_mode:plan.dispatch_mode,
    expected_parent:null,independent_review_sha256:null,actual_source_commit:null,actual_run_id:null,
    actual_job_id:null,actual_attempt:null,digest_key_count:keys.length,digest_bindings:bindings,
    independent_review_consumers:consumed,
    exact_activation_additions:["dispatch.json","independent_hosted_review.json","the reviewed workflow at its exact .github/workflows path"],
    provider_gates:[
      "Own immutable Git commit has exactly the independently reviewed operations parent.",
      "Own first push run has the same head, branch, workflow and repository.",
      "Bounded complete head/workflow run listing contains no competing original."],
    no_api_permission_change:true,no_api_retry:true,source_only:true,activation_owner:"Root",ref_mutations:0,
    source_manifest_sha256_binding:"The exact final immutable source_manifest.json digest is supplied at Root candidate construction; this field remains null here to avoid a self-hash cycle."};
  S.dispatch_contract=dispatch;S.dispatch_pin=json("activation_dispatch_contract.json",dispatch);
  check("new_dispatch_has_exact_27_current_digest_consumers",
    keys.length===27&&new Set(keys).size===27&&keys.includes("source_Root_API_adoption_sha256")&&keys.includes("dependency_union_sha256")&&
    !keys.includes("native_cache_trace_full_acceptance_sha256")&&!keys.includes("native_finite_label_full_acceptance_sha256"),
    {bounded_source_pin:H.pin(bindingSource),keys,actual_or_ref_mutations:0});
  S.review_fields={
    status:plan.required_review_status,compile_status:plan.required_compile_status,decoder_status:plan.required_decoder_status,
    module:C.module,module_count:1,endpoint_count:2,endpoints:clone(C.endpoints),
    accepted_dependencies:40,required_dependencies:40,target_closure:41,physical_import_paths:80,
    protected_paths:N.protected_paths,distinct_payloads:N.distinct_payloads,
    prospective_compile_protection_entries:N.compile_protections,prospective_official_protection_entries:N.official_protections,
    checkout_payload_count:N.checkout_payloads,checkout_payload_bytes:N.checkout_bytes,checkout_maximum_payload_bytes:N.checkout_maximum,
    source_sha256:S.source_pin.sha256,source_bytes:S.source_pin.bytes,source_git_blob:S.source_pin.git_blob,
    source_api_review_commit:C.peer_commit,source_api_review_sha256:S.api_pin.sha256,
    source_only:true,execution_authorized:false,planned_new_target_compiles:1,planned_same_object_kernel_replays:1,
    planned_fresh_imported_axiom_audits:1,planned_fresh_endpoint_count:2,target_source_modified_for_audit:false,
    target_axiom_print_commands:0,separate_kernel_and_axiom_receipts_required:true,
    decoder_source_reviewed:true,diagnostic_role_count:37,decoder_evaluation_calls:0,
    old_import_compiles:0,old_proof_replays:0,compiler_calls:0,checker_calls:0,proof_calls:0,subject_calls:0,
    original_log_requests:0,decoder_invocations:0,artifact_reads:0,fixture_calls:0,activation_calls:0,ref_mutations:0,
    first_timeout_seconds:60,official_timeout_per_step:60,address_space_limit_bytes:8589934592,lean_threads:1,
    stack_kib:262144,warning_as_error:true,...bindings,
    executable_gate_current_inputs_reviewed:true,checkout_literal_count_total_max_verified:true};
  check("new_review_contract_covers_every_current_coordinator_field",
    consumed.every(k=>k==="reviewed_commit"||Object.hasOwn(S.review_fields,k)),
    {consumer_fields:consumed,dynamic_fields:["reviewed_commit"],declared_fields:Object.keys(S.review_fields).length});
  for(const path of ["source_manifest.json","review_request.json","owned_decoder/review_request.json"])
    alias("history/accepted_finite_trace_operations/"+path,F.mapping[path]);
  put("README.md","# NativeSeededEdgeTrace: exact first compile and same-object acceptance preparation\n\n"+
    "Source-only packet for the unchanged 7,526-byte source at c34bed072b7ef066408dfd9c076ca58bceb837ec. "+
    "The current plan binds 40 accepted imports and the prospective 41-module closure. "+
    "The accepted Constructor and FiniteTrace source/object pairs are reused by immutable identity; no prior proof is replayed.\n\n"+
    "All 111 prior restoration paths and 109 prior payload locators are preserved exactly. "+
    "Only the explicit current additions in restoration_additions.json extend them. "+
    "Forward and inverse program-source deltas are recorded under derivations/seeded_edge_trace. "+
    "Unchanged donor material and every accepted review remain historical evidence. Current activation fields are only those bound by plan.json and activation_dispatch_contract.json.\n\n"+
    "Root alone may activate one independently reviewed candidate. Future stages are one target compile, one same-object kernel replay, and one fresh imported audit of the two ordered endpoints. "+
    "Each stage retains the 60-second, 8-GiB, one-thread, 262144-KiB-stack bounds and fatal warnings. "+
    "All actual tuple, original-log, object and proof-receipt slots remain null in this source packet. "+
    "Original log, decoder, artifact, subject, compiler, old-validator and activation calls during preparation are zero. P196 remains UNRESOLVED.\n");
  S.completed_stages.push("D_CURRENT_PLAN_AND_CONSUMER_CONTRACT");
  return {plan:S.plan_pin,coordinator:S.coordinator_pin,dispatch:S.dispatch_pin,digest_fields:keys.length,checks:S.checks.length};
}
