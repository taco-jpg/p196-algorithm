function(S,F,H,U,sources,incidents) {
  const {clone,need,put,json}=U,C=S.constants;
  need(S.preparation_complete===true&&S.resolved_failures.length===1,"Completed current comparisons required");
  need(!S.completed_stages.includes("F_FROZEN_REVIEW_PACKET"),"No finalization replay");
  S.construction_source_pins={};
  for(const [name,source] of Object.entries(sources))
    S.construction_source_pins[name]=put("metadata/source_construction/"+name,source.endsWith("\n")?source:source+"\n");
  S.derivations_pin=json("metadata/seeded_program_derivations.json",{schema:"p196-seeded-edge-trace-source-program-derivations-v1",
    donor_commit:C.donor_commit,derivations:S.derivations,forward_and_inverse_are_exact:true,
    source_program_invocations:0,official_helper_unchanged:clone(S.official_helper_pin)});
  S.checks_pin=json("metadata/seeded_author_checks.json",{schema:"p196-seeded-edge-trace-new-source-data-comparisons-v1",
    records:S.checks,current_passes:S.checks.filter(r=>r.pass).length,
    retained_resolved_failures:S.resolved_failures,unresolved_failures:[],
    prior_406_donor_comparisons_adopted_without_replay:true,prior_172_source_peer_checks_adopted_without_replay:true,
    prior_19_Root_source_API_checks_adopted_without_replay:true,
    prior_FULL_reviews_adopted_without_replay:true,all_subject_calls:0});
  S.incidents_pin=json("metadata/seeded_preparation_history.json",{
    schema:"p196-seeded-edge-trace-preparation-history-v1",metadata_incidents:incidents,
    constructor_failures:S.failures,resolved_comparison_failures:S.resolved_failures,
    accepted_sources_or_reviews_rewritten:false,old_predicates_replayed:0,subject_calls:0});
  S.construction_pin=json("metadata/seeded_construction_contract.json",{
    schema:"p196-seeded-edge-trace-pure-data-construction-contract-v1",
    source_only:true,constructor_language:"JavaScript V8",current_stage_A_invocations:1,
    recorded_subsequent_constructor_invocations:S.constructor_data_invocations,
    constructed_subject_program_invocations:0,python_subject_or_validator_invocations:0,
    published_input_sources_retained_exactly:true,accepted_donor_history_retained_exactly:true,
    known_dependency_FULLs:S.fulls.map(d=>({module:d.module,commit:d.commit,path:d.path,bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob})),
    source_functions:S.construction_source_pins,counts:S.counts,
    source_compiler_calls:0,kernel_calls:0,original_log_requests:0,decoder_invocations:0,
    fixture_calls:0,artifact_reads:0,activation_calls:0,ref_mutations:0,
    whole_native_CNF_equivalence:false,native_enablement:false,P196:"UNRESOLVED"});
  const excluded=["owned_decoder/review_request.json","review_request.json","source_manifest.json"];
  const files=Object.values(S.mapping).filter(x=>!excluded.includes(x.path)).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
  need(new Set(files.map(x=>x.path)).size===files.length,"Unique manifest paths");
  S.manifest={schema:"p196-hosted-native-seeded-edge-trace-source-manifest-v1",
    source_only:true,execution_authorized:false,module:C.module,source:clone(S.source_pin),
    source_api:{commit:C.peer_commit,...clone(S.api_pin)},source_API_Root_adoption:{commit:C.Root_API_commit,...clone(S.Root_API_pin)},
    accepted_dependencies:40,target_closure:41,original_paths_preserved:111,original_payloads_preserved:109,
    current_restored_paths:S.counts.protected_paths,current_payloads:S.counts.distinct_payloads,
    checkout_payloads:S.counts.checkout_payloads,checkout_payload_tree:S.index.git_tree,
    prospective_compile_protections:S.counts.compile_protections,prospective_official_protections:S.counts.official_protections,
    control_files_excluded_to_avoid_self_hash_cycle:excluded,all_subject_calls:0,all_current_target_actual_bindings_unbound:true,
    historical_donor_paths:"Unchanged donor evidence remains historical. Every overwritten accepted file has an exact history alias. Only current plan and dispatch consumer fields govern a later Root-owned activation.",
    source_derivations:S.derivations_pin,current_counts:S.counts_pin,consumer_path_coverage:S.coverage_pin,
    current_author_checks:S.checks_pin,construction_contract:S.construction_pin,
    retained_preparation_history:S.incidents_pin,files};
  S.manifest_pin=json("source_manifest.json",S.manifest);
  S.review_fields.source_manifest_sha256=S.manifest_pin.sha256;
  const currentPasses=S.checks.filter(x=>x.pass).length;
  S.review={schema:"p196-native-seeded-edge-trace-first-compile-operations-source-review-request-v1",
    status:"INDEPENDENT_OPERATIONS_AND_DECODER_SOURCE_REVIEW_REQUESTED",
    parent_commit:C.Root_API_commit,parent_tree:C.Root_API_tree,package:C.prefix,module:C.module,
    source:clone(S.source_pin),source_commit:C.source_commit,
    source_api:{commit:C.peer_commit,...clone(S.api_pin)},Root_source_API:{commit:C.Root_API_commit,...clone(S.Root_API_pin)},
    accepted_direct_FULLs:S.fulls.map(d=>({module:d.module,commit:d.commit,path:d.path,bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob})),
    required_review_status:S.plan.required_review_status,required_compile_status:S.plan.required_compile_status,
    required_decoder_status:S.plan.required_decoder_status,required_review_fields:S.review_fields,
    required_review_field_count:Object.keys(S.review_fields).length,
    required_dynamic_fields:{reviewed_commit:"The exact current immutable operations publication commit",reviewed_tree:"The exact current immutable operations root tree"},
    source_manifest:S.manifest_pin,plan:S.plan_pin,source_derivations:S.derivations_pin,
    current_consumer_path_coverage:S.coverage_pin,author_current_checks:S.checks_pin,
    new_metadata_validation_summary:{current_passes:currentPasses,retained_resolved_failures:1,unresolved_failures:0,
      subject_or_source_program_invocations:0,prior_comparisons_replayed:0},
    historical_donor_review_claims:{commit:C.donor_commit,current_passes:406,retained_resolved_failures:1,
      adopted_without_replay:true,all_111_paths_109_locators_79_checkout_records_preserved:true},
    review_scope:[
      "Review only the current additive source/text delta and its exact current consumer fields; retain accepted source/API and prior proof/operations evidence without replay.",
      "Require the genuine Constructor and FiniteTrace FULL pins and the exact 40-import/41-module closure.",
      "Check the exact 123 restoration, 124 compile and 146 prospective official protection paths; preserve every inherited row and payload locator.",
      "Check all new source-size, source-hash, status, import-count, checkout-total and dispatch literal consumers against the current plan.",
      "Check the 27 dispatch digest keys, all seven external parent source paths, all seven compile input paths and every dynamic dependency descriptor.",
      "Review the new uninvoked decoder and producer source, all 37 ordered roles, unchanged byte helpers and bounded whole-original policy.",
      "Return exactly the required fields with the observed immutable reviewed commit/tree. No activation or actual proof acceptance is authorized by this packet."
    ],
    forbidden_in_this_review:["Subject execution","Lean or compiler invocation","old validator replay","original-log or archive acquisition","decoder or fixture evaluation","branch/ref/workflow activation"],
    actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_attempt:null,actual_compile_receipt:null,
    actual_object:null,actual_kernel_receipt:null,actual_axiom_receipt:null,full_kernel_acceptance:false,
    activation_owner:"Root",P196:"UNRESOLVED"};
  S.request_pin=json("review_request.json",S.review);
  const decoderReview={schema:"p196-native-seeded-edge-trace-owned-decoder-source-review-request-v1",
    status:"INDEPENDENT_DECODER_SOURCE_REVIEW_REQUESTED",package:C.prefix,
    required_status:S.plan.required_decoder_status,module:C.module,source:clone(S.source_pin),
    plan:S.plan_pin,source_manifest:S.manifest_pin,decoder:clone(S.mapping["owned_decoder/decode_owned_original.js"]),
    producer:clone(S.mapping["print_retained_diagnostics.py"]),binding_contract:S.decoder_contract_pin,
    intake_contract:S.intake_pin,stdout_contract:S.stdout_pin,
    function_name:S.decoder_contract.function_name,protocol:S.decoder_contract.protocol,
    role_count:37,expected_success_exports:34,expected_success_absent:["coordinator_failure","restoration_failure","native_runtime_failed"],
    maximum_original_utf8_bytes:67108864,maximum_file_bytes:4194304,maximum_total_bytes:16777216,chunk_bytes:3072,
    exact_derivations:S.derivations.filter(x=>["owned_decoder/decode_owned_original.js","print_retained_diagnostics.py"].includes(x.path)),
    parent_decoder:{commit:C.donor_commit,source:F.mapping["owned_decoder/decode_owned_original.js"],
      contract:F.mapping["owned_decoder/binding_contract.json"],evaluation_replayed:false},
    required_current_bindings:{module:C.module,source_sha256:S.source_pin.sha256,source_bytes:S.source_pin.bytes,
      endpoint_count:2,endpoints:C.endpoints,accepted_dependencies:40,target_closure:41,
      plan_sha256:S.plan_pin.sha256,source_manifest_sha256:S.manifest_pin.sha256,
      owned_decoder_source_sha256:S.mapping["owned_decoder/decode_owned_original.js"].sha256,
      owned_decoder_contract_sha256:S.decoder_contract_pin.sha256,stdout_producer_sha256:S.mapping["print_retained_diagnostics.py"].sha256},
    actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_attempt:null,actual_original:null,
    configured_expected_provider_workspace:"/home/runner/work/p196-algorithm/p196-algorithm",actual_provider_workspace:null,
    decoder_invocations:0,fixture_calls:0,original_log_requests:0,artifact_reads:0,proof_calls:0,
    activation_owner:"Root",source_only:true,execution_authorized:false,full_kernel_acceptance:false,P196:"UNRESOLVED"};
  S.decoder_request_pin=json("owned_decoder/review_request.json",decoderReview);
  S.completed_stages.push("F_FROZEN_REVIEW_PACKET");
  S.preparation_complete=true;
  return {paths:Object.keys(S.mapping).length,manifest_rows:files.length,plan:S.plan_pin,manifest:S.manifest_pin,
    operations_request:S.request_pin,decoder_request:S.decoder_request_pin,checks:currentPasses,
    retained_resolved_failures:1,required_review_fields:Object.keys(S.review_fields).length};
}
