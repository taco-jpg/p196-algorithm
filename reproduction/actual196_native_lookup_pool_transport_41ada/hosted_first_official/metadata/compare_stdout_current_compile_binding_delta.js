function comparePoolStdoutCompileBindingDelta(input, hash) {
  const before=JSON.parse(input.beforeRaw), after=JSON.parse(input.afterRaw);
  const decoder=JSON.parse(input.decoderContractRaw);
  const beforeRequest=JSON.parse(input.beforeDecoderRequestRaw), afterRequest=JSON.parse(input.afterDecoderRequestRaw);
  const changes=["original_compiled_evidence","genuine_strict_acceptance_bound","current_actual_compile_source_run_job"];
  const records=[];
  function check(id,expected,observed) {
    const e=JSON.stringify(expected),o=JSON.stringify(observed);
    const entry={id,pass:e===o};
    if(e.length<500&&o.length<500){entry.expected=expected;entry.observed=observed;}
    else{entry.expected_json_sha256=hash.sha256Text(e).sha256;entry.observed_json_sha256=hash.sha256Text(o).sha256;}
    records.push(entry);
  }
  check("parent_original_compiled_evidence",null,before.original_compiled_evidence);
  check("parent_genuine_strict_acceptance_bound",false,before.genuine_strict_acceptance_bound);
  check("parent_actual_compile_tuple",null,before.current_actual_compile_source_run_job);
  check("corrected_original_compiled_evidence",decoder.original_compiled_evidence,after.original_compiled_evidence);
  check("corrected_strict_flag",true,after.genuine_strict_acceptance_bound);
  check("corrected_actual_compile_tuple",decoder.current_actual_compile_source_run_job,after.current_actual_compile_source_run_job);
  check("object_key_order_unchanged",Object.keys(before),Object.keys(after));
  for(const key of Object.keys(before).filter(k=>!changes.includes(k)))
    check("unchanged_stdout_field/"+key,before[key],after[key]);
  check("current_tuple_matches_appended_original_binding",after.original_compile_binding,after.current_actual_compile_source_run_job);
  check("original_intake_counters_match_decoder",decoder.original_compile_intake_counters,after.original_compile_intake_counters);
  check("original_intake_is_closed_once",{log_requests:1,decoder_invocations:1,artifact_reads:0,closed:true},after.original_compile_intake_counters);
  check("decoder_request_updated_descriptor",hash.describe(input.afterRaw),afterRequest.stdout_contract);
  for(const key of Object.keys(beforeRequest).filter(k=>k!=="stdout_contract"))
    check("unchanged_decoder_request_field/"+key,beforeRequest[key],afterRequest[key]);
  const restored=JSON.parse(input.afterRaw);
  for(const key of changes)restored[key]=before[key];
  check("three_field_exact_inverse",input.beforeRaw,JSON.stringify(restored,null,2)+"\n");
  const reconstructed=JSON.parse(input.beforeRaw);
  for(const key of changes)reconstructed[key]=decoder[key];
  check("three_field_exact_forward",input.afterRaw,JSON.stringify(reconstructed,null,2)+"\n");
  const inverseRequest=JSON.parse(input.afterDecoderRequestRaw);
  inverseRequest.stdout_contract=beforeRequest.stdout_contract;
  check("decoder_request_exact_inverse",input.beforeDecoderRequestRaw,JSON.stringify(inverseRequest,null,2)+"\n");
  return {schema:"p196-pool-stdout-current-compile-binding-delta-checks-v1",
    status:records.every(r=>r.pass)?"PASS_NEW_THREE_FIELD_METADATA_DELTA":"FAIL_NEW_THREE_FIELD_METADATA_DELTA",
    records:records.length,pass:records.filter(r=>r.pass).length,fail:records.filter(r=>!r.pass).length,
    comparisons:records,old_2035_checks_replayed:0,old_1507_checks_replayed:0,
    unavailable_independent_review_bodies_reconstructed:false,subject_calls:0,decoder_calls:0,
    compiler_calls:0,proof_calls:0,original_calls:0,ref_mutations:0,execution_authorized:false};
}
