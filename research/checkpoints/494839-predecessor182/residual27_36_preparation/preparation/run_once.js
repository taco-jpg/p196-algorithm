async function runSixPhase27EndpointsThrough36Once() {
  const H = eval("("+load("semantic_hashing_source")+")")();
  const expected = {"input":{"git_blob":"3ff03aacadda9b11251e692419c01357483db30f","bytes":9814,"sha256":"132e1f282bbb8e7c4277302f713d680c892eb16e47f583e1a56dec2241407f7f"},"evaluator":{"git_blob":"fa0123c3fd589234570c66456cfc60c69c3e1d1b","bytes":8402,"sha256":"f0441165624124e1130d12bde528456120a8bca4512bf3f27c20876964b96384"}};
  const inputRecord = load("semantic_residual36_input");
  const sourceRecord = load("semantic_residual36_evaluator");
  if (!inputRecord || !sourceRecord) throw Error("EXACT_INPUT_OR_SOURCE_MISSING");
  if (H.pin(inputRecord.text).git_blob !== expected.input.git_blob ||
      H.pin(sourceRecord.text).git_blob !== expected.evaluator.git_blob)
    throw Error("FROZEN_BINDING_MISMATCH");
  const prepared = load("semantic_residual36_preparation");
  if (!prepared || !prepared.remote_full_readback) throw Error("PREPARATION_NOT_DURABLE");
  if (load("semantic_residual36_attempt")) throw Error("ATTEMPT_ALREADY_CONSUMED");
  const consumed = {
    schema:"p196-six-phase27-36-consumed-activation-v1",
    status:"CONSUMED_OUTCOME_UNOBSERVED_UNTIL_ORIGINAL_RETURN",
    attempt:"six-phase27-36-v1",
    preparation:prepared.pin,
    input:expected.input,evaluator:expected.evaluator,
    scope:{source_phase:27,terminal_phase:36,roots:6,linked_contexts:27,inlets:[0,1]},
    limits:{wall_ms:15000,max_bit_obligations:2000,max_output_bytes:2097152},
    old_shorter4238:"CONSUMED_OUTCOME_UNOBSERVED_UNTOUCHED",
    started_utc:new Date().toISOString()
  };
  store("semantic_residual36_attempt",consumed);
  const consumedText=JSON.stringify(consumed,null,2)+"\n";
  const pub=eval("("+load("semantic_residual36_publish_source")+")");
  const consumedPin=await pub("execution01/CONSUMED.json",consumedText);
  store("semantic_residual36_attempt",Object.assign({},consumed,{consumed_pin:consumedPin}));
  const started=Date.now();
  let receipt, result;
  try {
    const evaluate=eval("("+sourceRecord.text+")");
    result=evaluate(JSON.parse(inputRecord.text));
    store("semantic_residual36_original_result",{
      text:result.text,pin:H.pin(result.text),value:result.result
    });
    const observedMs=Date.now()-started;
    if(observedMs>15000)throw Error("CONTROL_WALL_LIMIT");
    if(H.pin(result.text).bytes>2097152)throw Error("CONTROL_OUTPUT_LIMIT");
    receipt={
      schema:"p196-six-phase27-36-original-execution-v1",status:"COMPLETE",
      consumed:consumedPin,input:expected.input,evaluator:expected.evaluator,
      result:H.pin(result.text),observed_ms:observedMs,evaluator_ms:result.elapsed_ms,
      counts:result.result.counts,
      invocation_count:1,Lean_invocations:0,old_attempt_retries:0,
      execution_environment:"functions V8; no host process or filesystem probe"
    };
  } catch(error) {
    receipt={
      schema:"p196-six-phase27-36-original-execution-v1",status:"FAILED",
      consumed:consumedPin,input:expected.input,evaluator:expected.evaluator,
      observed_ms:Date.now()-started,error:String(error?.message||error),
      invocation_count:1,Lean_invocations:0,old_attempt_retries:0,
      retry_permitted:false
    };
  }
  const receiptText=JSON.stringify(receipt,null,2)+"\n";
  store("semantic_residual36_original_execution",{text:receiptText,pin:H.pin(receiptText),value:receipt});
  store("semantic_residual36_attempt",Object.assign({},consumed,{
    consumed_pin:consumedPin,status:receipt.status,receipt:H.pin(receiptText)
  }));
  return {receipt,result_pin:result?H.pin(result.text):null};
}
