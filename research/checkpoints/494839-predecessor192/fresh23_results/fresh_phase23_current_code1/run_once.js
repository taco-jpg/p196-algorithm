async function runFreshPhase23Code1Once() {
 const H=eval("("+load("semantic_hashing_source")+")")();
 const publish=eval("("+load("semantic_residual36_publish_source")+")");
 if(load("semantic_fresh23_code1_execution_latch"))throw Error("single phase23/current-code1 attempt already consumed");
 const boundary=load("semantic_fresh23_code1_boundary_artifact"),activation=load("semantic_fresh23_code1_activation_artifact");
 const evaluator=load("semantic_fresh23_code1_evaluator_artifact"),input=load("semantic_fresh23_code1_input_artifact"),trees=load("semantic_fresh23_code1_ast_artifact"),driver=load("semantic_fresh23_code1_driver_artifact"),api=load("semantic_fresh23_code1_api_artifact"),subject=load("semantic_fresh23_code1_contract_source");
 const require=(ok,label)=>{if(!ok)throw Error(label)};
 require(!!boundary&&!!activation,"exact parent activation required before consumption");
 require(activation.value.status==="PARENT_RELEASED_SINGLE_FIXED_EVALUATION","parent release required");
 require(JSON.stringify(activation.value.boundary)===JSON.stringify(boundary.pin),"activation boundary identity");
 require(activation.value.attempt==="phase23-current-code1-01"&&activation.value.retry_allowed===false,"single fixed attempt");
 for(const [name,artifact]of [["evaluator",evaluator],["input",input],["trees",trees],["driver",driver],["complete_api",api],["conditional_actual_source",subject]]){
  require(!!artifact,"artifact missing "+name);
  require(JSON.stringify(H.pin(artifact.text))===JSON.stringify(boundary.value.bindings[name]),"exact pin "+name);
 }
 const marker={schema:"p196-fresh-phase23-current-code1-once-consumed-v1",attempt:"phase23-current-code1-01",boundary:boundary.pin,activation:activation.pin,
  scope:boundary.value.scope,bindings:boundary.value.bindings,consumed_at_utc:new Date().toISOString(),retry_allowed:false,native_invocations:0,old_4238_attempt_read:false,old_1512_projection_repeated:false};
 store("semantic_fresh23_code1_execution_latch",marker);
 const markerText=JSON.stringify(marker,null,2)+"\n",markerPin=H.pin(markerText);
 const markerReceipt=await publish("fresh_phase23_current_code1/CONSUMED.json",markerText,markerPin.git_blob);
 store("semantic_fresh23_code1_consumed_artifact",{text:markerText,pin:markerPin,value:marker,receipt:markerReceipt});
 const started=Date.now();let result,exception=null;
 try{
  const evaluate=eval("("+evaluator.text.trim()+")");
  result=evaluate(JSON.parse(input.text),JSON.parse(trees.text),boundary.value.limits);
 }catch(error){
  exception={name:error.name,message:error.message,stack:error.stack};
  result={schema:"p196-fresh-phase23-current-code1-failed-invocation-v1",outcome:"EXCEPTION_NO_RETRY",exception,claim_holds:null};
 }
 const serialized=JSON.stringify(result)+"\n",elapsed=Date.now()-started,resultPin=H.pin(serialized);
 const receipt={schema:"p196-fresh-phase23-current-code1-original-execution-v1",attempt:"phase23-current-code1-01",boundary:boundary.pin,activation:activation.pin,consumed:markerPin,result:resultPin,
 elapsed_ms:elapsed,within_wall_bound:elapsed<=boundary.value.limits.wall_ms,within_output_bound:resultPin.bytes<=boundary.value.limits.max_output_bytes,
 outcome:result.outcome,exception,retry:false,invocations:1,execution_environment:"cloud V8 functions; no host or native invocation",native_invocations:0,recursive_search_calls:0};
 const receiptText=JSON.stringify(receipt,null,2)+"\n";
 store("semantic_fresh23_code1_original_result",{text:serialized,pin:resultPin,value:result});
 store("semantic_fresh23_code1_original_execution",{text:receiptText,pin:H.pin(receiptText),value:receipt});
 store("semantic_fresh23_code1_execution_latch",{...marker,completed:true,outcome:result.outcome,result:resultPin});
 const resultReadback=await publish("fresh_phase23_current_code1/RESULT_DATA.json",serialized,resultPin.git_blob);
 const executionReadback=await publish("fresh_phase23_current_code1/EXECUTION.json",receiptText,H.pin(receiptText).git_blob);
 return {result:resultPin,receipt,counts:result.counts,claim_holds:result.claim_holds,result_readback:resultReadback,execution_readback:executionReadback};
}
