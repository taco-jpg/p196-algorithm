function bindCanonicalBridgeCurrentPostcustody(inputs) {
  const {request, custody, boundary, tuple, observation, pins} = inputs;
  const records = [];
  function eq(name, actual, expected) {
    const pass = JSON.stringify(actual) === JSON.stringify(expected);
    records.push({name, actual, expected, pass});
  }
  const expectedActual = {
    source_commit:"87649ae477c3f381ab0461b290ea3f221858ffe4",
    source_tree:"46e0ff05c2cf392ca45c97936449711d62995e83",
    operations_parent:"ff4dbdba6296632e7cda64c240c183d1b59bc853",
    run_id:52132670072, job_id:161202952564, run_attempt:1,
    event:"push",
    branch:"research/41ada-saved-table-canonical-path-0001-first-compile",
    workflow_path:".github/workflows/research-41ada-saved-table-canonical-path-0001-first-compile.yml",
    provider_status:"completed", provider_conclusion:"failure"
  };
  const acceptedOperations = "b9fb0961873596e13bca6ce15f3e3cb879d6724a";
  const rawPin = {bytes:277329,sha256:"1fd599e29930370c1fca839708c73b6244547b1656e1b19157f0c227e1bb66bb",git_blob:"313e4e9ee9269c570fe55adcf36a88552ab53f26"};
  eq("request.actual.current_tuple", request.actual, expectedActual);
  eq("custody.actual.current_tuple", custody.actual, expectedActual);
  eq("boundary.actual.current_tuple", boundary.actual, expectedActual);
  eq("retained_Root_tuple.actual.current_tuple", tuple.actual, expectedActual);
  eq("request.required_field_count", request.required_field_count, 27);
  eq("request.required_field_map_count", Object.keys(request.required_fields).length, 27);
  eq("request.raw_identity", request.raw, rawPin);
  eq("custody.raw_identity", custody.original, rawPin);
  eq("observation.whole_raw_identity", observation.whole_raw_identity, rawPin);
  eq("request.current_operations", request.actual_tuple_binding.independent_source_operations, acceptedOperations);
  eq("boundary.current_operations", boundary.current_operations_acceptance, acceptedOperations);
  eq("tuple.current_operations", tuple.current_operations_acceptance, acceptedOperations);
  eq("retained_Root_tuple.status", tuple.status, "PASS_ACTUAL_FAILED_RUN_DIAGNOSTIC_BINDING");
  eq("retained_Root_tuple.result", [tuple.checks_passed,tuple.checks_failed], [16,0]);
  eq("boundary.decoder_matches_request", boundary.decoder, request.decoder);
  eq("boundary.producer_matches_request", boundary.producer, request.producer);
  eq("boundary.protocol_matches_request", boundary.protocol, request.required_fields.protocol);
  eq("boundary.role_count_matches_request", boundary.role_count, 37);
  eq("boundary.expected_workspace", boundary.configured_expected_provider_workspace, "/home/runner/work/p196-algorithm/p196-algorithm");
  eq("custody.status", custody.status, "WHOLE_RAW_SAVED_BEFORE_ANY_PROTOCOL_OBSERVATION");
  eq("custody.closed_ledger", [custody.original_requests,custody.original_scope_closed,custody.decoder_invocations,custody.archive_requests], [1,true,0,0]);
  eq("custody.protocol_not_preparsed", custody.protocol_parsed, false);
  eq("historical_preintake_ledger_retained", [boundary.original_requests,boundary.decoder_invocations,boundary.archive_requests], [0,0,0]);
  eq("observer.status", observation.status, "PASS_WHOLE_RAW_IDENTITY_THEN_TWO_CURRENT_METADATA_HEADERS");
  eq("observer.order", observation.observation_order, ["whole_raw_identity_verified","metadata_header_1_parsed","metadata_header_2_parsed"]);
  eq("observer.exact_two_JSON_parses", observation.json_parse_invocations, 2);
  eq("observer.selected_two_headers", observation.selected_header_count, 2);
  eq("observer.no_stage_inference", observation.stage_or_proof_outcome_inferred, false);
  eq("reviewer_original_decoder_archive_calls", [observation.original_requests,observation.decoder_invocations,observation.archive_requests], [0,0,0]);
  const required = {
    status:"PASS_CANONICAL_BRIDGE_CURRENT_POSTCUSTODY_ORIGINAL_BINDING",
    actual_source_commit:custody.actual.source_commit,
    actual_run_id:custody.actual.run_id,
    actual_job_id:custody.actual.job_id,
    run_attempt:custody.actual.run_attempt,
    operations_parent:custody.actual.operations_parent,
    raw_log_bytes:observation.whole_raw_identity.bytes,
    raw_log_sha256:observation.whole_raw_identity.sha256,
    raw_log_git_blob:observation.whole_raw_identity.git_blob,
    actual_provider_workspace:observation.actual_provider_workspace,
    protocol:observation.selected_headers[0].value.schema,
    diagnostic_role_count:observation.selected_headers[0].value.files_planned,
    decoder_sha256:boundary.decoder.sha256,
    decoder_bytes:boundary.decoder.bytes,
    maximum_headers:observation.maximum_headers,
    maximum_header_bytes_each:observation.maximum_header_bytes_each,
    whole_raw_identity_before_headers:observation.whole_raw_identity_before_headers,
    kind_key_order_independent:observation.kind_key_order_independent,
    payload_chunks_parsed:observation.payload_chunks_parsed,
    remaining_headers_parsed:observation.remaining_headers_parsed,
    terminal_records_parsed:observation.terminal_records_parsed,
    original_requests:custody.original_requests,
    decoder_invocations:custody.decoder_invocations,
    archive_requests:custody.archive_requests,
    source_operations_checks_replayed:0,
    full_kernel_acceptance:false,
    P196:"UNRESOLVED"
  };
  for (const [key,wanted] of Object.entries(request.required_fields)) eq("required_fields."+key,required[key],wanted);
  const failed=records.filter(r=>!r.pass).length;
  const review = {
    schema:"p196.independent.canonical_bridge.current_postcustody_binding.v1",
    ...required,
    status:failed===0?required.status:"FAIL_CANONICAL_BRIDGE_CURRENT_POSTCUSTODY_BINDING",
    reviewed_commit:"9729d21a03dda0e7b374c8610fb3e7078fcc20a4",
    reviewed_root_tree:"31e314e7fbe13d74cac3c6f6e37dd522cfd05f83",
    reviewed_prefix:"reproduction/actual196_saved_table_residue_potential_41ada/canonical_table_bridge/hosted_first_compile/original_first_compile_52132670072/raw_custody",
    actual:expectedActual,
    accepted_operations_review:acceptedOperations,
    retained_Root_tuple_checks:{passed:16,failed:0,replayed:false},
    exact_inputs:pins,
    whole_raw_custody:{commit:"9729d21a03dda0e7b374c8610fb3e7078fcc20a4",path:"original_job.log",...rawPin},
    observer:{invocations:1,closed:true,selected_line_numbers:observation.selected_headers.map(h=>h.line_number),selected_header_bytes:observation.selected_header_bytes},
    observed_metadata_kinds:observation.selected_headers.map(h=>h.kind),
    selected_second_role:observation.selected_headers[1].value.role,
    selected_second_path:observation.selected_headers[1].value.path,
    current_decoder:boundary.decoder,
    current_producer:boundary.producer,
    new_binding_comparisons:{passed:records.length-failed,failed,source_operations_replayed:0},
    reviewer_calls:{original:0,archive:0,decoder:0,compiler:0,kernel:0,proof:0,ref_mutation:0},
    Root_ledger:{original_requests:1,original_scope_closed:true,decoder_invocations:0,archive_requests:0},
    next_action_scope:"Root may reserve and invoke the already reviewed exact decoder once against this identical saved original, and must preserve all raw exports before semantic diagnosis. This review performs no decoder or payload observation.",
    actual_compiler_outcome:"UNOBSERVED",
    actual_kernel_outcome:"UNOBSERVED",
    actual_object:null,
    failure_diagnostics_only:true,
    proof_acceptance:false,
    limitations:[
      "The completed provider failure does not identify its restoration, compiler or verification cause.",
      "Only two bounded metadata headers were observed; file presence, byte counts and the exported role do not establish an execution-stage outcome.",
      "Previously accepted operations and Root actual-tuple checks were adopted without replay."
    ]
  };
  return {schema:"p196.independent.canonical_bridge.current_binding_comparisons.v1",records,passed:records.length-failed,failed,review,original_requests:0,decoder_invocations:0,old_checks_replayed:0};
}
