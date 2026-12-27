function resolveGeneric16WholeLogLiteral(I,initial) {
 const failed=initial.checks.filter(x=>!x.pass);
 if(failed.length!==1||failed[0].id!=="decoder.limit_literal.whole")throw Error("Narrow correction does not match the retained single finding");
 const raw=I["owned_decoder/decode_owned_original.js"].raw;
 const found=raw.match(/const MAX_ORIGINAL_LOG_UTF8_BYTES=(\d+);/);
 const observed=found?Number(found[1]):null;
 const checks=[
 {id:"resolution.whole_log_decimal_literal",pass:observed===67108864,actual:observed,expected:67108864,evidence:"Actual decoder source uses the exact decimal literal, not an arithmetic expression."},
 {id:"resolution.whole_log_contract",pass:observed===I["owned_decoder/binding_contract.json"].value.maximum_original_utf8_bytes,actual:observed,expected:I["owned_decoder/binding_contract.json"].value.maximum_original_utf8_bytes,evidence:"Current decoder contract retains the same 64 MiB byte bound."}
 ];
 return {schema:"p196.frontier.generic16.reviewer_selector_resolution.v1",status:checks.every(x=>x.pass)?"PASS":"FINDINGS",resolved_check_id:failed[0].id,initial_finding:failed[0],classification:"REVIEWER_ONLY_LITERAL_SPELLING_ASSUMPTION",source_change:false,passing_rows_replayed:0,subject_calls:0,checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length};
}
