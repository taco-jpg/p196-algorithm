function verifyConstructorSyntaxRepairDelta(oldSource,newSource,delta,parse,emit) {
 const rows=[]; const check=(id,observed,expected)=>{const row={id,status:JSON.stringify(observed)===JSON.stringify(expected)?"PASS":"FAIL",observed,expected};rows.push(row);emit(row);if(row.status!=="PASS")throw new Error(id);};
 const edit=delta.edits[0];
 check("one_edit",delta.edits.length,1);
 check("unique_old_span",oldSource.raw.split(edit.before).length-1,1);
 check("offset",oldSource.raw.indexOf(edit.before),edit.offset_utf16);
 check("forward_exact",oldSource.raw.replace(edit.before,edit.after)===newSource.raw,true);
 check("inverse_exact",newSource.raw.replace(edit.after,edit.before)===oldSource.raw,true);
 check("byte_delta",oldSource.pin.bytes-newSource.pin.bytes,1);
 check("old_pin",delta.old_source,oldSource.pin);
 check("new_pin",delta.new_source,newSource.pin);
 check("parse_status",parse.status,"PASS_NEW_SOURCE_PARSE_ONLY");
 check("parse_pin",parse.source,newSource.pin);
 check("parse_count",parse.parse_only_attempts,1);
 check("parse_return_not_invoked",parse.returned_function_invoked,false);
 check("new_body_calls",parse.constructor_body_invocations,0);
 check("search_calls",parse.search_invocations,0);
 check("old_parse_replays",parse.old_source_parse_replays,0);
 check("old_body_calls",delta.former_attempt.constructor_body_invocations,0);
 check("old_attempt_closed",delta.former_attempt.closed,true);
 check("old_retry_budget",delta.former_attempt.retry_budget,0);
 check("prior538replay",delta.prior_538_source_comparisons_replayed,0);
 check("new_reservation_required",delta.new_Root_reservation_required_before_body_invocation,true);
 return {schema:"p196.nine_alias398.constructor_syntax_delta_checks.v1",status:"PASS_MATERIAL_SOURCE_DELTA",passed:rows.length,failed:0,checks:rows,new_source_parse_only_calls:1,new_constructor_body_calls:0,search_calls:0,old_checks_replayed:0};
}