function(S,D,I,make,H) {
  const {clone,need,check,raw,oldRaw,alias,put,json,derive}=make(S,D,H),C=S.constants;
  S.compile_peer=clone(I.peer);S.Root_compile_acceptance=clone(I.Root);
  S.compile_peer_pin=put("original_compile_acceptance/independent_review.json",I.peer_raw);
  S.Root_compile_acceptance_pin=put("original_compile_acceptance/Root_strict_acceptance.json",I.Root_raw);
  S.compile_peer_commit="d75b2d57aae5d0e0a89800eb0f117d51ee6e0847";
  S.Root_compile_acceptance_commit="fe79b607ffeba614b4ea3510d8bcc680b81c6197";
  S.constants.original_compile_acceptance_pending=false;
  S.actual_compile_binding.status="BOUND_ACCEPTED_ORIGINAL_COMPILE_TO_DISTINCT_SAME_OBJECT_OFFICIAL_ONLY";
  S.actual_compile_binding.current_compile_peer={commit:S.compile_peer_commit,...S.compile_peer_pin};
  S.actual_compile_binding.current_Root_compile_acceptance={commit:S.Root_compile_acceptance_commit,
    tree:"e269885c221ea25d5445e414a64f3bf94954b48c",...S.Root_compile_acceptance_pin};
  S.actual_compile_binding.actual_compile_acceptance_pending=false;
  S.actual_compile_binding.retained_review_counts={Root_actual:45,independent:1238,Root_consumer:34,replayed:0};
  S.actual_compile_binding.original_official_helper_main_calls=0;
  S.actual_compile_binding_pin=json("actual_compile_binding.json",S.actual_compile_binding);
  const oldRequirements=S.restoration_pin,oldIndex=S.index_pin,oldRestorer=S.restorer_pin;
  S.restoration.actual_compiled_acceptance_pending=false;
  S.restoration.current_Root_strict_acceptance={commit:S.Root_compile_acceptance_commit,...S.Root_compile_acceptance_pin};
  S.restoration_pin=json("official_restoration_requirements.json",S.restoration);
  S.index.origin_requirements=S.restoration_pin;
  S.index_pin=json("official_checkout_payload_index.json",S.index);
  S.transport_pin=json("official_checkout_transport_contract.json",{
    schema:"p196-immutable-checkout-only-restoration-transport-v1",index:S.index_pin,
    tree:S.index.git_tree,entry_count:S.index.entry_count,total_bytes:S.index.total_payload_bytes,
    maximum_payload_bytes:S.index.maximum_payload_bytes,payload_network_fallback:false,
    payload_http_requests:0,payload_http_retries:0,original_90_payloads_retained_by_immutable_alias:true});
  S.restorer_pin=derive("restore_inputs.py",[
    [oldRequirements.sha256,S.restoration_pin.sha256,2],
    [oldIndex.sha256,S.index_pin.sha256,1],
    ["CHECKOUT_INDEX_BYTES = "+oldIndex.bytes,"CHECKOUT_INDEX_BYTES = "+S.index_pin.bytes,1]
  ],{baseRaw:S.bodies[oldRestorer.git_blob],basePin:oldRestorer,tag:"restorer_genuine_strict_acceptance_binding"});
  const simplePin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
  S.Root_consumer_fields={
    status:"PASS_ROOT_NATIVE_SEEDED_EDGE_TRACE_CLOSED_NAMESPACE_REPAIR1_STRICT_COMPILE",
    actual:{...C.original_tuple,conclusion:"failure"},
    module:S.module,source:simplePin(S.source_pin),object:simplePin(S.original_object),
    accepted_imports:40,total_closure:41,endpoints:S.endpoints,endpoint_count:2,
    compiler_status:"COMPILER_SUCCESS",returncode:0,prior_protections:123,compile_protections:124,
    all_protected_inputs_unchanged:true,source_compiler_calls:1,official_wrapper_launches:1,
    actual_kernel_calls:0,actual_fresh_axiom_audits:0,independent_actual_review_pending:false,
    root_strict_acceptance:true,strict_compilation_acceptance:true,full_kernel_acceptance:false,
    source_recompile_permitted_by_this_record:false,original_and_decoder_closed:true,
    complete_custody:C.custody_commit,independent_review_commit:S.compile_peer_commit,
    independent_current_failures:0,actual_axiom_lists:null
  };
  S.peer_consumer_fields={
    status:"PASS_NATIVE_SEEDED_EDGE_TRACE_CLOSED_NAMESPACE_REPAIR1_ORIGINAL_STRICT_COMPILE",
    compile_status:"ACCEPTED_ORIGINAL_STRICT_COMPILE_BYTES_OFFICIAL_PENDING",
    official_status:"VERIFIED_ACTUAL_PRE_HELPER_WRAPPER_STATUS_SELECTOR_FAILURE",
    reviewed_custody_commit:C.custody_commit,reviewed_custody_tree:C.custody_tree,
    source_commit:C.original_tuple.source_commit,source_tree:C.original_tuple.source_tree,
    operations_parent:C.original_tuple.operations_parent,run_id:C.original_tuple.run_id,
    job_id:C.original_tuple.job_id,attempt:1,event:"push",branch:C.original_tuple.branch,
    workflow_path:C.original_tuple.workflow_path,module:S.module,module_count:1,
    endpoint_count:2,endpoints:S.endpoints,source_sha256:S.source_pin.sha256,
    source_git_blob:S.source_pin.git_blob,source_bytes:S.source_pin.bytes,
    object_sha256:S.original_object.sha256,object_git_blob:S.original_object.git_blob,object_bytes:S.original_object.bytes,
    compile_receipt_sha256:S.actual_compile_binding.compiler_receipt.sha256,
    compile_report_sha256:S.actual_compile_binding.compiled_only_report.sha256,
    compiler_status:"COMPILER_SUCCESS",compiler_returncode:0,
    first_timeout_seconds:60,address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,warning_as_error:true,
    accepted_dependencies:40,required_dependencies:40,complete_target_closure:41,physical_import_paths:80,
    original_protected_inputs:123,actual_compile_protection_entries:124,
    protected_inputs_unchanged:true,current_source_target_compilations:1,compiler_helper_invocations:1,
    official_wrapper_attempts:1,official_helper_main_calls:0,official_replays:0,fresh_imported_axiom_audits:0,
    target_axiom_print_commands:0,target_source_modified_for_audit:false,old_import_compiles:0,old_proof_replays:0,
    full_kernel_acceptance:false,original_intake_closed:true,original_log_requests:1,decoder_invocations:1,
    original_artifact_reads:0,current_object_must_be_preserved_without_recompile:true
  };
  const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
  const same=(a,b)=>typeof a===typeof b&&JSON.stringify(canon(a))===JSON.stringify(canon(b));
  const rootChecks=Object.entries(S.Root_consumer_fields).map(([key,expected])=>({record:"Root",key,expected,observed:I.Root[key],pass:same(I.Root[key],expected)}));
  const peerChecks=Object.entries(S.peer_consumer_fields).map(([key,expected])=>({record:"peer",key,expected,observed:I.peer[key],pass:same(I.peer[key],expected)}));
  S.current_compile_consumer_rows=[...rootChecks,...peerChecks];
  S.compile_consumer_fields_pin=json("metadata/same_object_official_only/current_compile_acceptance_consumers.json",{
    schema:"p196-current-original-compile-acceptance-consumer-bindings-v1",
    Root:S.Root_compile_acceptance_pin,peer:S.compile_peer_pin,rows:S.current_compile_consumer_rows,
    prior_actual_verifiers_replayed:0,new_binding_comparisons:S.current_compile_consumer_rows.length});
  check("new_genuine_Root_strict_consumer_binding",rootChecks.every(x=>x.pass),
    {count:rootChecks.length,Root:S.Root_compile_acceptance_pin,current_full:false});
  check("new_genuine_independent_strict_consumer_binding",peerChecks.every(x=>x.pass),
    {count:peerChecks.length,peer:S.compile_peer_pin,current_full:false});
  check("new_exact_acceptance_linked_receipt_and_peer",
    I.Root.independent_review.sha256===S.compile_peer_pin.sha256&&
    I.Root.independent_review.git_blob===S.compile_peer_pin.git_blob&&
    I.Root.compile_receipt.sha256===S.actual_compile_binding.compiler_receipt.sha256&&
    I.Root.compiled_only_report.sha256===S.actual_compile_binding.compiled_only_report.sha256,
    {strict_record:S.Root_compile_acceptance_pin,original_report:S.actual_compile_binding.compiled_only_report});
  S.completed_stages.push("D_genuine_current_strict_acceptance");
  return S;
}