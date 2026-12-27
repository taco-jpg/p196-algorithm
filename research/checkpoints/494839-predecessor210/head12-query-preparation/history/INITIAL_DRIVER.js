async function runTwelveHeadsOriginalOnce() {
  const H=eval("("+load("integrity_source")+")")();
  function check(ok,label){if(!ok)throw Error(label);}
  function same(a,b){return a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;}
  check(!load("cp210_query_execution_latch"),"original attempt already consumed");
  const boundary=load("cp210_query_boundary"),release=load("cp210_query_release");
  check(boundary.pin.git_blob==="630b657a7943b3bfb4da599d6195da0d4ce8a2d9","frozen boundary");
  check(release&&release.value.status==="RELEASED_ONCE"&&same(release.value.boundary,boundary.pin),"independent peer release");
  const input=load("cp210_query_input"),program=load("cp210_query_program"),cache=load("cp209_old27_result");
  check(same(H.pin(input.text),boundary.value.input)&&same(H.pin(program.text),boundary.value.program),"exact input/program bytes");
  check(same(H.pin(cache.text),boundary.value.cache.result),"exact original saved cache");
  check(JSON.stringify(JSON.parse(input.text).old_cache)===JSON.stringify(JSON.parse(cache.text)),"whole cache copy");
  check(JSON.stringify(load("cp210_query_limits"))===JSON.stringify(boundary.value.limits),"exact limits");
  const consumed={schema:"p196-head12-original-consumed-v1",attempt:boundary.value.attempt,
    boundary:boundary.pin,release:release.pin,input:input.pin,program:program.pin,
    consumed_at_utc:new Date().toISOString(),retry_allowed:false};
  const ct=JSON.stringify(consumed,null,2)+"\n",cp=H.pin(ct);
  store("cp210_query_execution_latch",{stage:"CONSUMING",attempt:consumed.attempt,retry_allowed:false});
  const cr=await tools.mcp__codex_apps__github_create_blob({repository_full_name:"taco-jpg/p196-algorithm",encoding:"utf-8",content:ct});
  check(cr.structuredContent&&cr.structuredContent.sha===cp.git_blob,"consumption remote retention");
  store("cp210_consumed",{text:ct,pin:cp,value:consumed});
  store("cp210_query_execution_latch",{stage:"CONSUMED_INVOKING",attempt:consumed.attempt,retry_allowed:false});
  const started=Date.now();
  try {
    const fn=eval("("+program.text+")");
    const result=fn(JSON.parse(input.text),boundary.value.limits);
    const rt=JSON.stringify(result)+"\n",rp=H.pin(rt);
    store("cp210_original_result",{text:rt,pin:rp,value:result});
    const execution={schema:"p196-head12-original-execution-v1",status:result.status,
      attempt:consumed.attempt,consumed:cp,boundary:boundary.pin,release:release.pin,
      input:input.pin,program:program.pin,result:rp,counts:result.counts,
      elapsed_ms:Date.now()-started,physical_query_invocations:1,native_invocations:0,
      cached_edge_replays:0,retry_allowed:false};
    const et=JSON.stringify(execution,null,2)+"\n";
    store("cp210_original_execution",{text:et,pin:H.pin(et),value:execution});
    store("cp210_query_execution_latch",{stage:"COMPLETED_CONSUMED",attempt:consumed.attempt,
      result:rp,status:result.status,retry_allowed:false});
    return {status:result.status,result:rp,counts:result.counts};
  } catch(error) {
    store("cp210_query_execution_latch",{stage:"FAILED_CONSUMED",attempt:consumed.attempt,
      error:String(error),retry_allowed:false});
    throw error;
  }
}
