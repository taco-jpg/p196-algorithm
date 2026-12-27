function(S,F,H,make,diagnostic) {
 const {check,need,json}=make(S,F,H);
 need(S.checks.at(-1).id==="new_workflow_producer_decoder_names_are_distinct"&&S.checks.at(-1).pass===false,"Only the failed protocol-name selector may continue");
 S.constructor_data_invocations++;
 const producer=S.bodies[S.producer_pin.git_blob],decoder=S.bodies[S.decoder_pin.git_blob];
 const schema="p196-native-sample-facts-certificate-owned-original-compile-official-stdout-v1";
 check("new_protocol_uses_exact_declared_schema_and_current_function",diagnostic.predicates.distinct_branch===true&&diagnostic.predicates.workflow_branch_present===true&&diagnostic.predicates.decoder_current_function_name===true&&
  producer.includes("'schema': '"+schema+"'")&&decoder.includes(schema)&&
  decoder.includes("function decodeNativeSampleFactsCertificateOwnedCompileAndOfficialDiagnostics(log)"),
  {retained_three_successful_source_derivations:true,protocol_schema:schema,producer:S.producer_pin,decoder:S.decoder_pin,discarded_inapplicable_selector:"NATIVE_SAMPLE_FACTS_CERTIFICATE",subject_calls:0});
 S.failures=S.checks.filter(x=>!x.pass).map(x=>JSON.parse(JSON.stringify(x)));
 S.resolved_failures.push({failed_id:"new_workflow_producer_decoder_names_are_distinct",resolved_by:"new_protocol_uses_exact_declared_schema_and_current_function",cause:"The inherited protocol declares a lowercase schema and generic OWNED_DIAGNOSTIC markers; the attempted uppercase full-module selector does not exist.",source_program_modified:false,successful_source_derivations_replayed:0});
 S.selector_incident_pin=json("metadata/sample_facts_protocol_selector_incident.json",{diagnostic,resolution:S.resolved_failures.at(-1)});
 S.completed_stages.push("A1_COUNT_INDEPENDENT_SOURCE_DERIVATIVES_PENDING_DIRECT_FULL");
 return S;
}