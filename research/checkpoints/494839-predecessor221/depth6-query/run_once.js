function runRemaining7Depth6Once(payload, H, state, record) {
  "use strict";
  const started=Date.now();
  const ck=(v,m)=>{if(!v)throw new Error(m);};
  const pinEq=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
  ck(state && state.consumed===true && state.driver_entered!==true &&
    state.entered!==true,"SINGLE_CONSUMED_ATTEMPT_REQUIRED");
  ck(typeof record==="function","RETENTION_REQUIRED");
  state.driver_entered=true;state.original_calls=0;
  record({stage:"ENTERED_DRIVER_BEFORE_VALIDATION"});
  const boundary=JSON.parse(payload.boundary_text),release=JSON.parse(payload.release_text);
  const consumed=JSON.parse(payload.consumed_text);
  ck(boundary.schema==="p196-remaining7-depth6-single-execution-boundary-v1" &&
    boundary.attempt==="remaining7-depth6-phase53-through73-01" &&
    release.status==="PARENT_RELEASED_SINGLE_FIXED_EVALUATION" &&
    release.attempt===boundary.attempt && release.authorized_calls===1 &&
    pinEq(H.pin(payload.boundary_text),release.boundary) &&
    pinEq(H.pin(payload.driver_text),release.driver) &&
    consumed.status==="CONSUMED_BEFORE_INVOCATION" &&
    consumed.attempt===boundary.attempt && consumed.request_ordinal===1 &&
    pinEq(H.pin(payload.release_text),consumed.release) &&
    pinEq(H.pin(payload.boundary_text),consumed.boundary),"RELEASE_AND_CONSUMED_BINDING");
  ck(pinEq(H.pin(payload.program_text),boundary.program) &&
    pinEq(H.pin(payload.input_text),boundary.input) &&
    pinEq(H.pin(payload.cache_text),boundary.saved_cache) &&
    pinEq(H.pin(payload.driver_text),boundary.driver) &&
    pinEq(H.pin(payload.integrity_text),boundary.integrity_helper),"EXACT_PAYLOADS");
  ck(boundary.scope.roots===133 && boundary.scope.linked_parent_incidences===1368 &&
    boundary.scope.source_phase===53 && boundary.scope.terminal_phase===73 &&
    boundary.scope.source_depth===6 && boundary.scope.terminal_depth===1 &&
    boundary.scope.compatible_prior_records===0 &&
    boundary.limits.evaluator_wall_ms===45000 && boundary.limits.total_wall_ms===45000 &&
    boundary.limits.max_nodes===30000 && boundary.limits.max_bit_obligations===60000 &&
    boundary.limits.max_physical_records===60000 && boundary.limits.max_group_witnesses===133 &&
    boundary.limits.max_context_witnesses===1368 &&
    boundary.limits.output_utf8_bytes===134217728 &&
    boundary.authorized_calls===1 && boundary.old_query_replays===0 &&
    boundary.native_calls===0,"FIXED_SCOPE");
  const input=JSON.parse(payload.input_text),cache=JSON.parse(payload.cache_text);
  ck(Date.now()-started<boundary.limits.total_wall_ms,"PRE_ENTRY_WALL_LIMIT");
  let out,lastSnapshot=null;
  try {
    const evaluate=Function(payload.program_text+";return remaining7Depth6Phase53Through73;")();
    record({stage:"ORIGINAL_CALL_RESERVED_BEFORE_INVOCATION",attempt:boundary.attempt});
    state.entered=true;state.original_calls=1;
    out=evaluate(input,cache,snapshot=>{lastSnapshot=snapshot;record(snapshot);},
      started+boundary.limits.total_wall_ms);
  }catch(error){
    out={text:lastSnapshot?.text??null,result:lastSnapshot?.result??null,
      adoptable:false,execution_failure:String(error?.message||error)};
  }
  let result_pin=null,identity_failure=null;
  if(typeof out.text==="string"){
    record({stage:"RAW_RESULT_RETAINED_BEFORE_IDENTITY",text:out.text});
    try { result_pin=H.pin(out.text); }
    catch(error){identity_failure=String(error?.message||error);}
  }
  const elapsed_ms=Date.now()-started;
  const within_byte_bound=result_pin!==null &&
    result_pin.bytes<=boundary.limits.output_utf8_bytes;
  const final={...out,result_pin,identity_failure,within_byte_bound,
    attempt:boundary.attempt,original_calls:state.original_calls,retries:0,
    driver_elapsed_ms:elapsed_ms,
    adoptable:out.adoptable===true&&within_byte_bound&&identity_failure===null&&
      elapsed_ms<=boundary.limits.total_wall_ms,
    driver_failure:identity_failure!==null?"IDENTITY_FAILURE":
      !within_byte_bound?"FINALIZED_RAW_OUTPUT_LIMIT_OR_MISSING":
      elapsed_ms>boundary.limits.total_wall_ms?"TOTAL_WALL_LIMIT":null};
  record({stage:"FINAL_OUTCOME",post_retention_checked:false,
    adoption_status:"PROVISIONAL_BEFORE_FINAL_RETENTION",outcome:final});
  const after_retention_ms=Date.now()-started;
  return {...final,driver_elapsed_ms:after_retention_ms,post_retention_checked:true,
    adoptable:final.adoptable===true&&after_retention_ms<=boundary.limits.total_wall_ms,
    driver_failure:after_retention_ms>boundary.limits.total_wall_ms?
      "POST_RETENTION_WALL_LIMIT":final.driver_failure};
}
