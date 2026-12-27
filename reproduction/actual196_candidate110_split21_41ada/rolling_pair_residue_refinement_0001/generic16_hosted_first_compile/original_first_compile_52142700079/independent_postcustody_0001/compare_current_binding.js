function checkGeneric16Postcustody(x,emit){
 const rows=[];const eq=(id,a,b)=>{const row={id,status:typeof a===typeof b&&JSON.stringify(a)===JSON.stringify(b)?"PASS":"FAIL",observed:a,expected:b};rows.push(row);emit(row);};
 eq("required_field_count",Object.keys(x.request.required_fields).length,27);
 for(const[k,v]of Object.entries(x.request.required_fields))eq("required/"+k,x.fields[k],v);
 for(const[name,o]of [["custody",x.custody],["boundary",x.boundary],["Root_actual_metadata",x.tuple]])
  for(const[k,v]of Object.entries(x.request.actual))eq(name+"/actual/"+k,o.actual[k],v);
 eq("current_root_source_acceptance",x.custody.operations_review,x.request.actual_tuple_binding.independent_source_operations);
 eq("Root_metadata_acceptance",x.tuple.current_operations_acceptance,x.custody.operations_review);
 eq("Root_preintake",x.custody.preintake_commit,x.request.Root_preintake_adoption);
 eq("Root_metadata_checks_adopted_not_replayed",x.tuple.checks_passed,16);
 eq("Root_metadata_failures",x.tuple.checks_failed,0);
 eq("source/current_parent",x.request.actual.operations_parent,x.operations_commit);
 eq("source/branch",x.request.actual.branch,x.plan.branch);
 eq("source/workflow",x.request.actual.workflow_path,x.plan.workflow_path);
 for(const k of ["bytes","sha256","git_blob"]){
  eq("whole/raw/"+k,x.whole[k],x.request.raw[k]);
  eq("custody/raw_log/"+k,x.custody.raw_log[k],x.request.raw[k]);
  eq("boundary/raw_log/"+k,x.boundary.raw_log[k],x.request.raw[k]);
  eq("decoder/"+k,x.request.decoder[k],x.decoder_pin[k]);
  eq("producer/"+k,x.request.producer[k],x.producer_pin[k]);
 }
 eq("decoder/function",x.request.decoder.function_name,x.contract.function_name);
 eq("boundary/decoder",x.boundary.decoder,x.request.decoder);
 eq("boundary/producer",x.boundary.producer,x.request.producer);
 eq("protocol/current_contract",x.binding.protocol,x.contract.protocol);
 eq("roles/current_contract",x.binding.role_count,x.contract.role_count);
 eq("workspace/current_contract",x.binding.actual_provider_workspace,x.contract.configured_expected_provider_workspace);
 eq("workspace/frozen_boundary",x.binding.actual_provider_workspace,x.boundary.configured_expected_provider_workspace);
 eq("workspace/historical_null_preserved",x.boundary.actual_provider_workspace,null);
 eq("observer/invocations",x.observer_invocations,1);
 eq("observer/status",x.observation.status,"PASS_TWO_METADATA_HEADERS_ONLY");
 eq("observer/headers",x.observation.header_JSON_parses,2);
 eq("observer/failed_checks",x.observation.checks.filter(c=>!c.pass).length,0);
 eq("observer/limit_respected",x.observation.observations.every(o=>o.json_utf8_bytes<=8192),true);
 eq("observer/no_payload",x.observation.payload_chunks_parsed,0);
 eq("observer/no_remaining_headers",x.observation.remaining_headers_parsed,0);
 eq("observer/no_terminal",x.observation.terminal_records_parsed,0);
 eq("identity/before_any_header",x.whole.header_JSON_parses_before_identity,0);
 eq("custody/closed",x.custody.sole_original_closed,true);
 eq("binding/root_only",x.binding.decoder_call_owner,"Root");
 eq("binding/root_consumer_required",x.binding.Root_consumer_and_one_use_reservation_required,true);
 eq("binding/all_exports_first",x.binding.all_decoded_exports_must_be_saved_before_semantics,true);
 eq("binding/no_reviewer_execution",x.binding.reviewer_execution_authorized,false);
 for(const k of ["maximum_file_bytes","maximum_total_bytes","chunk_bytes"])eq("bounds/"+k,x.binding[k],x.request.scope.first_required_fields[k]);
 eq("bounds/original",x.binding.maximum_original_utf8_bytes,67108864);
 eq("stage/no_proof_acceptance",x.binding.full_kernel_acceptance,false);
 return {schema:"p196.generic16.independent_postcustody.current_checks.v1",passed:rows.filter(r=>r.status==="PASS").length,failed:rows.filter(r=>r.status==="FAIL").length,checks:rows,prior_source_operations_checks_replayed:0,Root_actual_checks_adopted:16,observer_checks_separate:x.observation.checks.length};
}
