function runFresh43Once(payload, H, state, record) {
  "use strict";
  const started=Date.now();
  const ck=(v,m)=>{if(!v)throw new Error(m);};
  const pinEq=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
  ck(state && state.consumed===true && state.entered!==true,"SINGLE_CONSUMED_ATTEMPT_REQUIRED");
  ck(typeof record==="function","RETENTION_REQUIRED");
  const boundary=JSON.parse(payload.boundary_text),release=JSON.parse(payload.release_text);
  const consumed=JSON.parse(payload.consumed_text);
  ck(boundary.schema==="p196-fresh43-single-execution-boundary-v1" &&
    boundary.attempt==="fresh43-phase45-through53-01" &&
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
    pinEq(H.pin(payload.driver_text),boundary.driver),"EXACT_PAYLOADS");
  ck(boundary.scope.roots===43 && boundary.scope.linked_contexts===102 &&
    boundary.scope.source_phase===45 && boundary.scope.terminal_phase===53 &&
    boundary.limits.evaluator_wall_ms===15000 && boundary.limits.total_wall_ms===30000 &&
    boundary.limits.output_utf8_bytes===134217728 &&
    boundary.authorized_calls===1 && boundary.old_query_replays===0 &&
    boundary.native_calls===0,"FIXED_SCOPE");
  const input=JSON.parse(payload.input_text),cache=JSON.parse(payload.cache_text);
  ck(Date.now()-started<boundary.limits.total_wall_ms,"PRE_ENTRY_WALL_LIMIT");
  state.entered=true;state.original_calls=1;
  record({stage:"ENTERED_ORIGINAL_EVALUATION",attempt:boundary.attempt});
  let out;
  try {
    const evaluate=Function(payload.program_text+";return fresh43Phase45Through53;")();
    out=evaluate(input,cache,snapshot=>record(snapshot));
  }catch(error){
    out={text:null,result:null,adoptable:false,execution_failure:String(error?.message||error)};
  }
  const elapsed_ms=Date.now()-started;
  const final={...out,attempt:boundary.attempt,original_calls:1,retries:0,
    driver_elapsed_ms:elapsed_ms,adoptable:out.adoptable===true&&elapsed_ms<=boundary.limits.total_wall_ms,
    driver_failure:elapsed_ms>boundary.limits.total_wall_ms?"TOTAL_WALL_LIMIT":null};
  record({stage:"FINAL_OUTCOME",post_retention_checked:false,
    adoption_status:"PROVISIONAL_BEFORE_FINAL_RETENTION",outcome:final});
  const after_retention_ms=Date.now()-started;
  return {...final,driver_elapsed_ms:after_retention_ms,post_retention_checked:true,
    adoptable:final.adoptable===true&&after_retention_ms<=boundary.limits.total_wall_ms,
    driver_failure:after_retention_ms>boundary.limits.total_wall_ms?
      "POST_RETENTION_WALL_LIMIT":final.driver_failure};
}
