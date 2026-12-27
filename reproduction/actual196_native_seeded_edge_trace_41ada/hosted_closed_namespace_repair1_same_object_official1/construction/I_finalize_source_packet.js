function(S,D,I,make,H) {
  const {clone,need,check,raw,oldRaw,alias,put,json,derive}=make(S,D,H),C=S.constants;
  S.construction_source_pins=[];
  S.construction_source_pins.push(put("construction/source_text_helpers.js",I.helpers));
  S.construction_source_pins.push(put("construction/exact_byte_identity.js",I.identity));
  for(const row of I.stages) {
    S.construction_source_pins.push(put("construction/"+row.name+".js",row.source));
    json("construction/invocations/"+row.name+".json",row.invocation);
  }
  S.construction_source_pins.push(put("construction/I_finalize_source_packet.js",I.finalizer));
  const failureScope=I.failed_scope;
  json("construction/history/failed_branch_literal_cardinality.json",failureScope);
  for(const [key,pin] of [["source_manifest.json",D.manifest_pin],["review_request.json",D.request_pin],["owned_decoder/review_request.json",D.decoder_request_pin]])
    alias("history/original_closed_namespace_repair1_compile/"+key,pin);
  S.derivations_pin=json("metadata/same_object_official_only/exact_source_derivations.json",{
    schema:"p196-exact-forward-inverse-source-derivation-index-v1",donor_commit:C.donor_commit,
    actual_constructor_method:"V8 source/data transformation; no Python builder or subject program execution",
    derivatives:S.derivations,current_source:S.source_pin,current_object:S.original_object,
    Lean_source_changed:false,unchanged_official_helper:S.official_helper_pin,subject_calls:0,old_checks_replayed:0});
  S.checks_pin=json("metadata/same_object_official_only/author_new_comparisons.json",{
    schema:"p196-official-only-new-source-data-comparisons-v1",
    new_source_comparison_records:S.checks,new_source_passes:S.checks.filter(x=>x.pass).length,
    new_source_failures:S.checks.filter(x=>!x.pass).length,
    exact_current_compile_acceptance_fields:S.current_compile_consumer_rows,
    current_compile_acceptance_field_passes:S.current_compile_consumer_rows.filter(x=>x.pass).length,
    current_compile_acceptance_field_failures:S.current_compile_consumer_rows.filter(x=>!x.pass).length,
    current_review_conjunct_fields:S.current_review_consumer_binding_rows,
    retained_constructor_incidents:S.failures,old_checks_replayed:0,
    source_programs_invoked:0,compiler_calls:0,proof_calls:0,original_calls:0,decoder_invocations:0});
  S.construction_pin=json("metadata/same_object_official_only/construction_contract.json",{
    schema:"p196-official-only-reproducible-V8-source-construction-v1",
    source_files:S.construction_source_pins,
    completed_constructor_data_invocations_before_finalization:S.constructor_data_invocations,
    finalizer_observation:"The immutable publication companion retains the actual finalization receipt.",
    exact_donor:{commit:C.donor_commit,tree:C.donor_tree,prefix:C.donor_prefix,paths:Object.keys(D.mapping).length},
    saved_custody:{commit:C.custody_commit,prefix:C.custody_prefix,manifest:S.original_manifest_pin},
    current_strict_Root:S.Root_compile_acceptance_pin,current_strict_peer:S.compile_peer_pin,
    exact_existing_bytes_used_without_reattribution:true,new_math_source_edits:0,
    historical_compiler_calls:1,new_compiler_calls:0,subject_or_runtime_executions:0,
    no_fake_Python_builder_execution:true,source_only:true,execution_authorized:false});
  const activePrograms=new Set(["run_first_official.py","restore_inputs.py","official/run_same_object.py",
    "official/replay_owned_module.py","print_retained_diagnostics.py","owned_decoder/decode_owned_original.js",
    "workflow.yml.draft","helpers/download_bootstrap_artifacts.py","helpers/restore_runtime_portable.py"]);
  const activeMetadata=new Set(["plan.json","actual_compile_binding.json","activation_dispatch_contract.json",
    "official_restoration_requirements.json","official_restoration_additions.json","official_checkout_payload_index.json",
    "official_checkout_transport_contract.json","original_stage_materialization.json","expected_official_protection_shape.json",
    "current_scope_contract.json","scope_and_acceptance_contract.json","original_intake_contract.json","stdout_budget.json",
    "stdout_export_contract.json","owned_decoder/binding_contract.json","README.md"]);
  const exclusions=["source_manifest.json","review_request.json","owned_decoder/review_request.json"];
  const scopeFor=path=>activePrograms.has(path)?"CURRENT_SOURCE_PROGRAM_NOT_INVOKED":
    activeMetadata.has(path)||path.startsWith("metadata/same_object_official_only/")?"CURRENT_SOURCE_OR_BINDING_METADATA":
    path.startsWith("original_compile_evidence/")||path.startsWith("original_compile_acceptance/")?"EXACT_ACCEPTED_ORIGINAL_COMPILE_CUSTODY":
    path.startsWith("official_checkout_payloads/")?"CURRENT_EXACT_CHECKOUT_ALIAS":
    path.startsWith("construction/")||path.startsWith("derivations/same_object_official_only/")?"NEW_SOURCE_CONSTRUCTION_AND_DERIVATION_EVIDENCE":
    path.startsWith("compile_source/")?"ORIGINAL_COMPILE_SOURCE_READ_ONLY_NO_RECOMPILE":
    "PRESERVED_HISTORICAL_DONOR_OR_PREPUBLICATION_SOURCE";
  S.manifest={
    schema:"p196-hosted-native-seeded-edge-trace-same-object-official-only-source-manifest-v1",
    source_only:true,execution_authorized:false,module:S.module,source:S.source_pin,object:S.original_object,
    original_compile_tuple:C.original_tuple,original_strict_acceptance:S.Root_compile_acceptance_pin,
    current_strict_peer:S.compile_peer_pin,accepted_dependencies:40,target_closure:41,
    original_compile_protected_paths:123,actual_original_compile_protections:124,
    current_restored_paths:S.counts.restored_paths,current_payloads:S.counts.distinct_payloads,
    checkout_payloads:S.counts.checkout_payloads,checkout_payload_tree:S.index.git_tree,
    prospective_official_protections:S.counts.official_protections,planned_new_target_compiles:0,
    all_new_official_actual_bindings_unbound:true,accepted_old_compiler_tuple_retained:true,
    historical_donor:{commit:C.donor_commit,prefix:C.donor_prefix,all_original_paths_preserved:true},
    control_files_excluded_to_avoid_self_hash_cycle:exclusions,
    source_derivations:S.derivations_pin,current_counts:S.counts_pin,consumer_path_coverage:S.coverage_pin,
    current_author_checks:S.checks_pin,construction_contract:S.construction_pin,
    current_compile_acceptance_consumers:S.compile_consumer_fields_pin,
    all_subject_calls:{compiler:0,checker:0,proof:0,original:0,decoder:0,old_validator:0,activation:0,ref_mutations:0},
    files:Object.values(S.mapping).filter(x=>!exclusions.includes(x.path)).sort((a,b)=>a.path.localeCompare(b.path))
      .map(x=>({...x,scope:scopeFor(x.path)}))};
  S.manifest_pin=json("source_manifest.json",S.manifest);
  S.review_fields={...S.review_fields,source_manifest_sha256:S.manifest_pin.sha256};
  S.review={
    schema:"p196-native-seeded-edge-trace-same-object-official-only-review-request-v1",
    status:"FROZEN_SOURCE_ONLY_INDEPENDENT_OPERATIONS_AND_DECODER_REVIEW_REQUIRED",
    parent_commit:S.Root_compile_acceptance_commit,parent_tree:"e269885c221ea25d5445e414a64f3bf94954b48c",
    package:C.prefix,module:S.module,source:S.source_pin,object:S.original_object,
    source_commit:D.constants.source_commit,source_api:{commit:D.constants.source_api_commit,...D.api_pin},
    Root_source_API:{commit:D.constants.Root_api_commit,...D.Root_API_pin},
    original_compile_tuple:C.original_tuple,original_compile_binding:S.actual_compile_binding_pin,
    strict_Root:{commit:S.Root_compile_acceptance_commit,...S.Root_compile_acceptance_pin},
    strict_peer:{commit:S.compile_peer_commit,...S.compile_peer_pin},
    required_review_status:C.required_review_status,required_decoder_status:C.required_decoder_status,
    required_review_fields:S.review_fields,required_review_field_count:Object.keys(S.review_fields).length,
    required_dynamic_fields:{reviewed_commit:"Exact immutable current operations commit",
      independent_decoder_review:"Exact matching independent current decoder review",
      source_manifest_sha256:S.manifest_pin.sha256},
    plan:S.plan_pin,source_manifest:S.manifest_pin,coordinator:S.coordinator_pin,
    source_derivations:S.derivations_pin,current_consumer_path_coverage:S.coverage_pin,
    author_current_checks:S.checks_pin,full_review_conjunct_bindings:S.current_review_consumer_binding_pin,
    historical_checks_retained_without_replay:{source_semantics:true,original_strict_peer:1238,
      Root_actual:45,Root_consumer:34,old_validator_replays:0},
    review_scope:[
      "Current 40 imports / 41 closure and exact accepted old object/source/receipt, with separate original and new official tuples.",
      "Zero target compiler and installer dispatches; exact saved-stage materialization and current 142-path restoration.",
      "Current full wrapper review conjunct, 158-path official protection shape and both ordered 60-second / 8-GiB proof commands.",
      "Current 29-role producer/decoder paths, bounds and original-prefixed saved evidence distinction.",
      "All changed dependent pins, source-only forward/inverse deltas, and retained historical failures."],
    forbidden_in_this_review:["subject execution","target compilation","kernel replay","imported audit","original acquisition",
      "decoder or fixture evaluation","old-validator replay","ref or workflow activation"],
    actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_attempt:null,
    actual_kernel_receipt:null,actual_axiom_receipt:null,actual_full_acceptance:null,
    compiler_calls:0,full_kernel_acceptance:false,source_only:true,execution_authorized:false,
    activation_owner:"Root",P196:"UNRESOLVED"};
  S.request_pin=json("review_request.json",S.review);
  const decoderBindings={
    status:C.required_decoder_status,reviewed_operations_commit:"EXACT_CURRENT_OPERATIONS_COMMIT",
    package:C.prefix,branch:C.branch,workflow_path:C.workflow,module:S.module,
    source_sha256:S.source_pin.sha256,source_bytes:S.source_pin.bytes,
    original_object_sha256:S.original_object.sha256,original_object_bytes:S.original_object.bytes,
    original_compile_tuple:C.original_tuple,original_compile_binding_sha256:S.actual_compile_binding_pin.sha256,
    plan_sha256:S.plan_pin.sha256,source_manifest_sha256:S.manifest_pin.sha256,
    producer_sha256:S.producer_pin.sha256,producer_git_blob:S.producer_pin.git_blob,producer_bytes:S.producer_pin.bytes,
    decoder_sha256:S.decoder_pin.sha256,decoder_git_blob:S.decoder_pin.git_blob,decoder_bytes:S.decoder_pin.bytes,
    binding_contract_sha256:S.decoder_contract_pin.sha256,intake_contract_sha256:S.intake_pin.sha256,
    stdout_contract_sha256:S.stdout_pin.sha256,function_name:C.decoder_function,protocol:C.protocol,
    role_count:29,expected_success_exports:26,maximum_original_utf8_bytes:67108864,maximum_file_bytes:4194304,
    maximum_total_bytes:16777216,chunk_bytes:3072,planned_new_target_compiles:0,endpoint_count:2,
    accepted_dependencies:40,target_closure:41,decoder_invocations:0,fixture_calls:0,original_log_requests:0,
    full_kernel_acceptance:false};
  S.decoder_request={
    schema:"p196-native-seeded-edge-trace-same-object-official-only-decoder-source-review-request-v1",
    status:"FROZEN_SOURCE_ONLY_INDEPENDENT_CURRENT_DECODER_REVIEW_REQUIRED",package:C.prefix,required_status:C.required_decoder_status,
    module:S.module,source:S.source_pin,original_object:S.original_object,original_compile_tuple:C.original_tuple,
    plan:S.plan_pin,source_manifest:S.manifest_pin,decoder:S.decoder_pin,producer:S.producer_pin,
    binding_contract:S.decoder_contract_pin,intake_contract:S.intake_pin,stdout_contract:S.stdout_pin,
    function_name:C.decoder_function,protocol:C.protocol,role_count:29,expected_success_exports:26,
    expected_success_absent:S.stdout.expected_success_absent_roles,maximum_original_utf8_bytes:67108864,
    maximum_file_bytes:4194304,maximum_total_bytes:16777216,chunk_bytes:3072,
    exact_derivations:S.derivations.filter(x=>["owned_decoder/decode_owned_original.js","print_retained_diagnostics.py"].includes(x.path)),
    parent_decoder:{commit:C.donor_commit,source:D.decoder_pin,contract:D.decoder_contract_pin},
    required_current_bindings:decoderBindings,required_current_binding_count:Object.keys(decoderBindings).length,
    actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_attempt:null,actual_original:null,
    configured_expected_provider_workspace:"/home/runner/work/p196-algorithm/p196-algorithm",actual_provider_workspace:null,
    decoder_invocations:0,fixture_calls:0,original_log_requests:0,artifact_reads:0,proof_calls:0,
    activation_owner:"Root",source_only:true,execution_authorized:false,full_kernel_acceptance:false,P196:"UNRESOLVED"};
  S.decoder_request_pin=json("owned_decoder/review_request.json",S.decoder_request);
  S.preparation_complete=true;S.publication_status="UNPUBLISHED_SOURCE_ONLY";
  S.completed_stages.push("I_final_current_source_packet");
  return S;
}