function checkResidual24Controls() {
 const H=eval("("+load("semantic_hashing_source")+")")();
 const helperRows=load("semantic_fresh23_code1_preparation_comparison").value.whole_helpers;
 const evaluator=load("semantic_residual24_evaluator_artifact"),driver=load("semantic_residual24_driver_artifact");
 const controls=[];
 const ck=(id,pass)=>{controls.push({id,pass:!!pass});if(!pass)throw Error(id);};
 const wholeHelpers=helperRows.map(r=>{
  ck("helper.full_once."+r.name,evaluator.text.split(r.after).length===2);
  ck("helper.pin."+r.name,JSON.stringify(H.pin(r.after))===JSON.stringify(r.pin));
  return{name:r.name,before:r.after,after:r.after,pin:r.pin};
 });
 for(const [kind,a]of [["evaluator",evaluator],["driver",driver]]){
  const fn=eval("("+a.text.trim()+")"); // Syntax parse only; the resulting function is never invoked.
  ck("syntax."+kind,typeof fn==="function");
 }
 ck("unused.new_attempt_latch",load("semantic_residual24_execution_latch")===undefined);
 ck("unused.new_activation",load("semantic_residual24_activation_artifact")===undefined);
 ck("old_consumed_untouched",load("semantic_fresh23_code1_execution_latch")?.completed===true);
 for(const k of ["gateThree 0","partialEdgeB","oneGuard 25","code.val/2=1","gates.2.2.2.2","guards.2.2.1"])
  ck("actual.token."+k,k==="partialEdgeB"?load("semantic_residual24_contract_source").text.includes("guardedTripleForestStepClaim 24"):load("semantic_residual24_contract_source").text.includes(k));
 ck("limits.108",evaluator.text.includes("limits.max_obligations===108"));
 ck("limits.15seconds",evaluator.text.includes("limits.wall_ms===15000"));
 ck("limits.1MiB",evaluator.text.includes("limits.max_output_bytes===1048576"));
 ck("driver.exact_hash_loop",driver.text.includes('JSON.stringify(H.pin(artifact.text))===JSON.stringify(boundary.value.bindings[name])'));
 ck("driver.consumed_before_evaluate",driver.text.indexOf('await publish("fresh_residual24_to25/CONSUMED.json"')<driver.text.indexOf('result=evaluate('));
 ck("driver.release_before_marker",driver.text.indexOf('PARENT_RELEASED_SINGLE_FIXED_EVALUATION')<driver.text.indexOf('store("semantic_residual24_execution_latch",marker)'));
 ck("driver.no_retry",driver.text.includes('EXCEPTION_NO_RETRY')&&driver.text.includes('retry:false'));
 return {controls,wholeHelpers,evaluator_invocations:0,native_invocations:0};
}