async function runFreshCode3Once() {
  const H=eval("("+load("semantic_hashing_source")+")")();
  const publish=eval("("+load("semantic_residual36_publish_source")+")");
  if(load("semantic_fresh_code3_execution_latch"))throw Error("single attempt already consumed");
  const boundary=load("semantic_fresh_code3_boundary_artifact");
  const evaluator=load("semantic_fresh_code3_evaluator_artifact");
  const input=load("semantic_fresh_code3_input_artifact");
  const trees=load("semantic_fresh_code3_ast_artifact");
  const require=(ok,label)=>{if(!ok)throw Error(label)};
  for(const [name,artifact]of [["evaluator",evaluator],["input",input],["trees",trees]]){
    const expected=boundary.value.bindings[name];
    require(JSON.stringify(H.pin(artifact.text))===JSON.stringify(expected),"exact pin "+name);
  }
  require(boundary.value.release.status==="PARENT_RELEASED_SINGLE_FIXED_EVALUATION",
    "release required");
  const marker={schema:"p196-fresh-code3-once-consumed-v1",attempt:"phase22-code3-01",
    boundary:boundary.pin,scope:boundary.value.scope,bindings:boundary.value.bindings,
    consumed_at_utc:new Date().toISOString(),retry_allowed:false,
    native_invocations:0,old_4238_attempt_read:false,old_1512_projection_repeated:false};
  store("semantic_fresh_code3_execution_latch",marker);
  const markerText=JSON.stringify(marker,null,2)+"\n";
  const markerReceipt=await publish("fresh_code3_step22/CONSUMED.json",markerText,H.pin(markerText).git_blob);
  store("semantic_fresh_code3_consumed_artifact",{text:markerText,pin:H.pin(markerText),receipt:markerReceipt});
  const started=Date.now();let result,exception=null;
  try{
    const evaluate=eval("("+evaluator.text.trim()+")");
    result=evaluate(JSON.parse(input.text),JSON.parse(trees.text),boundary.value.limits);
  }catch(error){
    exception={name:error.name,message:error.message,stack:error.stack};
    result={schema:"p196-fresh-code3-fixed-implication-failed-invocation-v1",
      outcome:"EXCEPTION_NO_RETRY",exception,claim_holds:null};
  }
  const serialized=JSON.stringify(result)+"\n";
  const elapsed=Date.now()-started,resultPin=H.pin(serialized);
  const receipt={schema:"p196-fresh-code3-original-execution-v1",attempt:"phase22-code3-01",
    boundary:boundary.pin,consumed:H.pin(markerText),result:resultPin,
    elapsed_ms:elapsed,within_wall_bound:elapsed<=boundary.value.limits.wall_ms,
    within_output_bound:resultPin.bytes<=boundary.value.limits.max_output_bytes,
    outcome:result.outcome,exception,retry:false,invocations:1,
    execution_environment:"cloud V8 functions; no host or native invocation",
    native_invocations:0,recursive_search_calls:0};
  store("semantic_fresh_code3_original_result",{text:serialized,pin:resultPin,value:result});
  store("semantic_fresh_code3_original_execution",{text:JSON.stringify(receipt,null,2)+"\n",pin:H.pin(JSON.stringify(receipt,null,2)+"\n"),value:receipt});
  store("semantic_fresh_code3_execution_latch",{...marker,completed:true,outcome:result.outcome,result:resultPin});
  return{result:resultPin,receipt,counts:result.counts,claim_holds:result.claim_holds};
}
