async function runForced24Code0To25Once() {
  const H=eval("("+load("cp208_typed_integrity").text+")")();
  const boundary=load("cp208_forced24_boundary");
  const release=load("cp208_forced24_release");
  const artifacts={
    evaluator:load("cp208_forced24_evaluator"),
    input:load("cp208_forced24_input"),
    trees:load("cp208_residual24_old_trees"),
    driver:load("cp208_forced24_driver"),
    conditional_actual_source:load("cp208_forced24_conditional_source"),
    integrity_helper:load("cp208_typed_integrity")
  };
  const require=(ok,label)=>{if(!ok)throw Error(label);};
  require(!load("cp208_forced24_execution_latch"),"original forced24 attempt already consumed");
  require(boundary&&release&&release.value.status==="RELEASED_SINGLE_FIXED_EVALUATION","exact release missing");
  require(release.value.attempt==="forced24-code0-to25-01"&&release.value.retry_allowed===false,"attempt identity");
  require(JSON.stringify(release.value.boundary)===JSON.stringify(boundary.pin),"release boundary");
  for(const[name,a]of Object.entries(artifacts))
    require(a&&JSON.stringify(H.pin(a.text))===JSON.stringify(boundary.value.bindings[name]),"binding "+name);
  async function retain(name,text) {
    const pin=H.pin(text);
    const response=await tools.mcp__codex_apps__github_create_blob({
      repository_full_name:"taco-jpg/p196-algorithm",content:text,encoding:"utf-8"});
    require(response.structuredContent?.sha===pin.git_blob,"remote blob "+name);
    const all=load("cp208_forced24_execution_artifacts")||[];
    all.push({name,pin});store("cp208_forced24_execution_artifacts",all);
    return {name,pin};
  }
  const consumed={schema:"p196-forced24-code0-to25-consumed-v1",
    attempt:"forced24-code0-to25-01",boundary:boundary.pin,release:release.pin,
    bindings:boundary.value.bindings,scope:boundary.value.scope,
    consumed_at_utc:new Date().toISOString(),retry_allowed:false};
  store("cp208_forced24_execution_latch",consumed);
  const consumedArtifact=await retain("CONSUMED.json",JSON.stringify(consumed,null,2)+"\n");
  store("cp208_forced24_consumed",consumedArtifact);
  let result,exception=null;
  const start=Date.now();
  try {
    const evaluate=eval("("+artifacts.evaluator.text.trim()+")");
    result=evaluate(JSON.parse(artifacts.input.text),JSON.parse(artifacts.trees.text),boundary.value.limits);
  } catch(error) {
    exception={name:error.name,message:error.message,stack:error.stack};
    result={schema:"p196-forced24-code0-to25-failed-original-v1",
      outcome:"EXCEPTION_NO_RETRY",claim_holds:null,exception};
  }
  const evaluatorElapsed=Date.now()-start;
  store("cp208_forced24_original_result_value",result);
  store("cp208_forced24_execution_latch",{...consumed,evaluator_returned:true,outcome:result.outcome});
  const text=JSON.stringify(result)+"\n";
  const pin=H.pin(text);
  store("cp208_forced24_original_result",{text,pin});
  const parts=[];
  for(let offset=0;offset<text.length;offset+=250000){
    const index=parts.length,part=text.slice(offset,offset+250000);
    const artifact=await retain("RESULT.part"+String(index).padStart(3,"0")+".txt",part);
    parts.push({index,offset,...artifact.pin});
    store("cp208_forced24_result_parts",parts);
  }
  const transport={schema:"p196-forced24-code0-to25-result-transport-v1",whole:pin,
    encoding:"UTF-8; exact ordered concatenation; no inserted bytes",parts};
  const transportArtifact=await retain("RESULT_TRANSPORT.json",JSON.stringify(transport,null,2)+"\n");
  const receipt={schema:"p196-forced24-code0-to25-original-execution-v1",
    attempt:consumed.attempt,boundary:boundary.pin,release:release.pin,
    consumed:consumedArtifact.pin,result:pin,transport:transportArtifact.pin,
    evaluator_elapsed_ms:evaluatorElapsed,outcome:result.outcome,exception,
    within_output_bound:pin.bytes<=boundary.value.limits.max_output_bytes,
    within_wall_bound:evaluatorElapsed<=boundary.value.limits.wall_ms,
    counts:result.counts,claim_holds:result.claim_holds,
    invocations:1,retry:false,old54_repeated:false,native_invocations:0,
    execution_environment:"Cloud V8; fixed new4504-source single-step implication"};
  const receiptArtifact=await retain("EXECUTION.json",JSON.stringify(receipt,null,2)+"\n");
  store("cp208_forced24_original_execution",{...receiptArtifact,value:receipt});
  store("cp208_forced24_execution_latch",{...consumed,completed:true,
    result:pin,transport:transportArtifact.pin,execution:receiptArtifact.pin,outcome:result.outcome});
  return {result:pin,transport:transportArtifact.pin,execution:receiptArtifact.pin,
    counts:result.counts,claim_holds:result.claim_holds,outcome:result.outcome,parts:parts.length};
}
