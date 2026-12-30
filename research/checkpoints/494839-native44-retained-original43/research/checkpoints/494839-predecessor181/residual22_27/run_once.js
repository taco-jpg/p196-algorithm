async function runSixResidualHeadsThrough27Once() {
  const H = eval("("+load("semantic_hashing_source")+")")();
  const expected = {"input":{"git_blob":"c307caf4c00cc5e9c7de57047177a0aaff9204a9","bytes":6559,"sha256":"c031c0bb3bd703249d9e52a1dd1504cb4213278a0aae6ddba75e92a0a231814a"},"evaluator":{"git_blob":"70e03458bd2e172f49df5eeaeccb408d8566c337","bytes":9144,"sha256":"4ad9906f8019c1879addf9491b54ba2f2482408155f5378bf353fd074cfa9e13"}};
  const inputRecord = load("semantic_residual27_input");
  const sourceRecord = load("semantic_residual27_evaluator");
  if (!inputRecord || !sourceRecord) throw Error("EXACT_INPUT_OR_SOURCE_MISSING");
  if (H.pin(inputRecord.text).git_blob !== expected.input.git_blob ||
      H.pin(sourceRecord.text).git_blob !== expected.evaluator.git_blob)
    throw Error("FROZEN_BINDING_MISMATCH");
  const prepared = load("semantic_residual27_preparation");
  if (!prepared || !prepared.remote_full_readback) throw Error("PREPARATION_NOT_DURABLE");
  if (load("semantic_residual27_attempt")) throw Error("ATTEMPT_ALREADY_CONSUMED");
  const consumed = {
    schema:"p196-six-head22-27-consumed-activation-v1",
    status:"CONSUMED_OUTCOME_UNOBSERVED_UNTIL_ORIGINAL_RETURN",
    attempt:"six-head22-27-v1",
    preparation:prepared.pin,
    input:expected.input,evaluator:expected.evaluator,
    scope:{source_phase:22,terminal_phase:27,seeds:6,codes:8,inlets:[0,1]},
    limits:{wall_ms:15000,max_bit_obligations:1000,max_output_bytes:1048576},
    old_shorter4238:"CONSUMED_OUTCOME_UNOBSERVED_UNTOUCHED",
    started_utc:new Date().toISOString()
  };
  store("semantic_residual27_attempt",consumed);
  const consumedText=JSON.stringify(consumed,null,2)+"\n";
  const pub=eval("("+load("semantic_residual27_publish_source")+")");
  const consumedPin=await pub("execution01/CONSUMED.json",consumedText);
  store("semantic_residual27_attempt",Object.assign({},consumed,{consumed_pin:consumedPin}));
  const started=Date.now();
  let receipt, result;
  try {
    const evaluate=eval("("+sourceRecord.text+")");
    result=evaluate(JSON.parse(inputRecord.text));
    store("semantic_residual27_original_result",{
      text:result.text,pin:H.pin(result.text),value:result.result
    });
    const observedMs=Date.now()-started;
    if(observedMs>15000)throw Error("CONTROL_WALL_LIMIT");
    if(H.pin(result.text).bytes>1048576)throw Error("CONTROL_OUTPUT_LIMIT");
    receipt={
      schema:"p196-six-head22-27-original-execution-v1",status:"COMPLETE",
      consumed:consumedPin,input:expected.input,evaluator:expected.evaluator,
      result:H.pin(result.text),observed_ms:observedMs,evaluator_ms:result.elapsed_ms,
      counts:result.result.counts,
      invocation_count:1,Lean_invocations:0,old_attempt_retries:0,
      execution_environment:"functions V8; no host process or filesystem probe"
    };
  } catch(error) {
    receipt={
      schema:"p196-six-head22-27-original-execution-v1",status:"FAILED",
      consumed:consumedPin,input:expected.input,evaluator:expected.evaluator,
      observed_ms:Date.now()-started,error:String(error?.message||error),
      invocation_count:1,Lean_invocations:0,old_attempt_retries:0,
      retry_permitted:false
    };
  }
  const receiptText=JSON.stringify(receipt,null,2)+"\n";
  store("semantic_residual27_original_execution",{text:receiptText,pin:H.pin(receiptText),value:receipt});
  store("semantic_residual27_attempt",Object.assign({},consumed,{
    consumed_pin:consumedPin,status:receipt.status,receipt:H.pin(receiptText)
  }));
  return {receipt,result_pin:result?H.pin(result.text):null};
}
