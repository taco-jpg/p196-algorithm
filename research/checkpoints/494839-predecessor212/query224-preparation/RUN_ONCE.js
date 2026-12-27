async function runRemaining224OriginalOnce() {
  const H=eval("("+load("integrity_source")+")")();
  function check(ok,label){if(!ok)throw Error(label);}
  function same(a,b){return a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;}
  check(!load("fixed224_query_execution_latch"),"original attempt already consumed");
  const boundary=load("fixed224_query_boundary"),release=load("fixed224_query_release");
  check(boundary.pin.git_blob==="817ac6cb8a08a0761060a78f316083e9b4210621","frozen boundary");
  check(release&&release.value.status==="RELEASED_ONCE"&&same(release.value.boundary,boundary.pin),"independent peer release");
  check(same(H.pin(load("integrity_source")),boundary.value.integrity_helper),"exact typed integrity helper");
  check(same(H.pin(load("fixed224_query_driver").text),release.value.driver),"exact released driver");
  const input=load("fixed224_query_input"),program=load("fixed224_query_program"),cache=load("fixed224_old51_original");
  check(same(H.pin(input.text),boundary.value.input)&&same(H.pin(program.text),boundary.value.program),"exact input/program bytes");
  check(same(H.pin(cache.text),boundary.value.cache.result),"exact original saved cache");
  check(JSON.stringify(JSON.parse(input.text).old_cache)===JSON.stringify(JSON.parse(cache.text)),"whole cache copy");
  check(JSON.stringify(load("fixed224_query_limits"))===JSON.stringify(boundary.value.limits),"exact limits");
  const consumed={schema:"p196-remaining224-original-consumed-v1",attempt:boundary.value.attempt,
    boundary:boundary.pin,release:release.pin,input:input.pin,program:program.pin,
    consumed_at_utc:new Date().toISOString(),retry_allowed:false};
  const ct=JSON.stringify(consumed,null,2)+"\n",cp=H.pin(ct);
  store("fixed224_query_execution_latch",{stage:"CONSUMING",attempt:consumed.attempt,retry_allowed:false});
  const cr=await tools.mcp__codex_apps__github_create_blob({repository_full_name:"taco-jpg/p196-algorithm",encoding:"utf-8",content:ct});
  check(cr.structuredContent&&cr.structuredContent.sha===cp.git_blob,"consumption remote retention");
  store("fixed224_consumed",{text:ct,pin:cp,value:consumed});
  store("fixed224_query_execution_latch",{stage:"CONSUMED_INVOKING",attempt:consumed.attempt,retry_allowed:false});
  const started=Date.now();
  let produced=null,serialized=null,resultPin=null,invoked=false;
  try {
    const fn=eval("("+program.text+")");
    invoked=true;
    produced=fn(JSON.parse(input.text),boundary.value.limits);
    store("fixed224_original_result_value",produced);
    serialized=JSON.stringify(produced)+"\n";
    store("fixed224_original_result_text",serialized);
    resultPin=H.pin(serialized);
    store("fixed224_original_result",{text:serialized,pin:resultPin,value:produced});
    const finalizedElapsed=Date.now()-started;
    const withinBound=finalizedElapsed<=boundary.value.limits.wall_ms;
    const withinByteBound=resultPin.bytes<=boundary.value.limits.max_output_bytes;
    const status=!withinByteBound?"FINALIZATION_OUTPUT_LIMIT_UNADOPTED":
      withinBound?produced.status:"FINALIZATION_WALL_LIMIT_UNADOPTED";
    const execution={schema:"p196-remaining224-original-execution-v2",status,
      raw_status:produced.status,adoptable:withinBound&&withinByteBound&&produced.status==="COMPLETE",
      final_output_bytes:resultPin.bytes,max_output_bytes:boundary.value.limits.max_output_bytes,
      within_final_output_bound:withinByteBound,within_wall_bound:withinBound,
      attempt:consumed.attempt,consumed:cp,boundary:boundary.pin,release:release.pin,
      input:input.pin,program:program.pin,result:resultPin,counts:produced.counts,
      elapsed_ms:finalizedElapsed,wall_ms:boundary.value.limits.wall_ms,
      time_boundary:"After graph execution,complete raw serialization,all three identity computations and raw-result storage; before the short receipt serialization.",
      physical_query_invocations:1,native_invocations:0,cached_edge_replays:0,retry_allowed:false};
    const et=JSON.stringify(execution,null,2)+"\n";
    store("fixed224_original_execution_value",execution);
    store("fixed224_original_execution_text",et);
    store("fixed224_original_execution",{text:et,pin:H.pin(et),value:execution});
    store("fixed224_query_execution_latch",{stage:"COMPLETED_CONSUMED",attempt:consumed.attempt,
      result:resultPin,status,adoptable:execution.adoptable,retry_allowed:false});
    return {status,raw_status:produced.status,adoptable:execution.adoptable,
      result:resultPin,counts:produced.counts,elapsed_ms:finalizedElapsed};
  } catch(error) {
    const failure={schema:"p196-remaining224-original-finalization-failure-v1",
      status:"FAILED_CONSUMED_UNADOPTED",attempt:consumed.attempt,consumed:cp,
      boundary:boundary.pin,release:release.pin,input:input.pin,program:program.pin,
      error:String(error),elapsed_ms:Date.now()-started,adoptable:false,
      preserved:{produced_value:produced!==null,serialized_text:serialized!==null,
        result_pin:resultPin,raw_status:produced?produced.status:null,
        execution_value:!!load("fixed224_original_execution_value"),
        execution_text:!!load("fixed224_original_execution_text")},
      physical_query_invocations:invoked?1:0,native_invocations:0,retry_allowed:false};
    const ft=JSON.stringify(failure,null,2)+"\n";
    store("fixed224_failure_receipt_value",failure);store("fixed224_failure_receipt_text",ft);
    try { store("fixed224_failure_receipt",{text:ft,pin:H.pin(ft),value:failure}); }
    catch(pinError) { store("fixed224_failure_receipt_pin_error",String(pinError)); }
    store("fixed224_query_execution_latch",{stage:"FAILED_CONSUMED",attempt:consumed.attempt,
      error:String(error),adoptable:false,preserved:failure.preserved,retry_allowed:false});
    return {status:failure.status,error:failure.error,adoptable:false,preserved:failure.preserved};
  }
}
