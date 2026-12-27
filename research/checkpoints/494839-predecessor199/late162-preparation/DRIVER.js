async function runLateResidual162Phase53Through69Once(activationPin) {
  "use strict";
  const expected={"input":{"git_blob":"e0a80ea94ed94ab58d19b5e95cbdd0c763084dcf","bytes":323472,"sha256":"c14a21208cc713383e7138c1018251d570afa7e189ed335630fa2fecad971753"},"evaluator":{"git_blob":"de5edf69e0fb053b2af8b21fe9038ddbdfd5e533","bytes":12057,"sha256":"953a71f4bfc444b8bcab85b6aaf8a80915c055e5c8e963c603ee224967bb7401"},"boundary":{"git_blob":"fe15dbab8f0d13357ddb7bd8c8b84511193ad656","bytes":3288,"sha256":"c5023d30cfe6c2326bad164cc5207c0394fe9b1c98fafea3777f2abf3b7703cb"},"hashing":{"git_blob":"1ebd84ae81299219fea7e7bff27531a869190d82","bytes":3091,"sha256":"36dea9354deb15d4c6b5c0fa7de94d823f0bfd355c6156d6f539180ca44cba1c"},"bounded_hashing":{"git_blob":"26860846d74aef2277ff7f19c4be485c8eb392e2","bytes":3111,"sha256":"1196d8d932e7d379b485bb7bf2db3988149a4aa3b7dbe8c6dda6e5ea5c9add96"}};
  const repository="taco-jpg/p196-algorithm";
  const hashingText=load("root_late_residual162_to69_hashing")?.text;
  if(typeof hashingText!=="string")throw Error("HASH_SOURCE_MISSING");
  const H=Function(hashingText+";return frontierIntegrity();")();
  const same=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
  const need=(b,m)=>{if(!b)throw Error(m);};
  const fullPin=p=>p&&/^[0-9a-f]{40}$/.test(p.git_blob)&&
    Number.isSafeInteger(p.bytes)&&p.bytes>0&&/^[0-9a-f]{64}$/.test(p.sha256);
  need(same(H.pin(hashingText),expected.hashing),"HASH_SOURCE_PIN");
  const boundedText=load("root_late_residual162_to69_bounded_hashing")?.text;
  need(typeof boundedText==="string"&&same(H.pin(boundedText),expected.bounded_hashing),"BOUNDED_HASH_SOURCE_PIN");
  const HB=Function(boundedText+";return frontierIntegrityBounded();")();
  const pinResult=text=>{
    need(text.length<=134217728,"RESULT_BYTES_BEFORE_HASH");
    const bytes=new Uint8Array(text.length);
    for(let i=0;i<text.length;i++){
      const n=text.charCodeAt(i);need(n<=127,"RESULT_ASCII_BEFORE_HASH");bytes[i]=n;
    }
    const header=H.utf8("blob "+bytes.length+"\0");
    let gitBytes=new Uint8Array(header.length+bytes.length);
    gitBytes.set(header);gitBytes.set(bytes,header.length);
    const git_blob=HB.sha1Bytes(gitBytes);gitBytes=null;
    return {git_blob,bytes:bytes.length,sha256:HB.sha256Bytes(bytes)};
  };
  const getRecord=(key,pin)=>{
    const r=load(key);need(r&&typeof r.text==="string"&&same(r.pin,pin)&&same(H.pin(r.text),pin),"FROZEN_BINDING:"+key);
    return r;
  };
  const input=getRecord("root_late_residual162_to69_input",expected.input);
  const source=getRecord("root_late_residual162_to69_program",expected.evaluator);
  const boundary=getRecord("root_late_residual162_to69_boundary",expected.boundary);
  const prepared=load("root_late_residual162_to69_preparation");
  need(prepared&&prepared.remote_full_readback&&fullPin(prepared.pin),"PREPARATION_NOT_DURABLE");
  const activation=load("root_late_residual162_to69_activation");
  need(typeof activationPin==="string"&&/^[0-9a-f]{40}$/.test(activationPin)&&
    activation&&typeof activation.text==="string"&&same(H.pin(activation.text),activation.pin)&&
    activation.pin.git_blob===activationPin,"ACTIVATION_PIN");
  const a=JSON.parse(activation.text);
  need(a.schema==="p196-late162-phase53-through69-activation-v1"&&a.ready===true&&
    a.attempt==="late-residual162-phase53-through69-execution01"&&
    same(a.input,expected.input)&&same(a.evaluator,expected.evaluator)&&
    same(a.boundary,expected.boundary)&&same(a.preparation,prepared.pin)&&
    fullPin(a.independent_review)&&a.authorized_evaluator_calls===1&&
    a.old_query_calls===0&&a.native_calls===0,"ROOT_RELEASE_REQUIRED");
  need(!load("root_late_residual162_to69_execution_attempt"),"ATTEMPT_ALREADY_CONSUMED");
  const reviewRead=await tools.mcp__codex_apps__github_fetch_blob({
    repository_full_name:repository,blob_sha:a.independent_review.git_blob});
  const reviewText=reviewRead.structuredContent?.content;
  need(typeof reviewText==="string"&&same(H.pin(reviewText),a.independent_review),"INDEPENDENT_REVIEW_READBACK");
  store("root_late_residual162_to69_execution_review_at_activation",{text:reviewText,pin:a.independent_review});
  const publish=async(path,text)=>{
    const pin=H.pin(text),ledger=load("root_late_residual162_to69_execution_publication")||[];
    ledger.push({path,pin,status:"CREATE_REQUEST_NOT_YET_OBSERVED"});
    store("root_late_residual162_to69_execution_publication",ledger);
    const created=await tools.mcp__codex_apps__github_create_blob({
      repository_full_name:repository,encoding:"utf-8",content:text});
    need(created.structuredContent?.sha===pin.git_blob,"CREATE_PIN:"+path);
    ledger[ledger.length-1].status="CREATED_READBACK_PENDING";
    store("root_late_residual162_to69_execution_publication",ledger);
    const read=await tools.mcp__codex_apps__github_fetch_blob({
      repository_full_name:repository,blob_sha:pin.git_blob});
    need(read.structuredContent?.content===text,"COMPLETE_READBACK:"+path);
    ledger[ledger.length-1].status="REMOTE_FULL_READBACK";
    store("root_late_residual162_to69_execution_publication",ledger);
    return pin;
  };
  const consumed={
    schema:"p196-late162-phase53-through69-consumed-v1",
    status:"CONSUMED_OUTCOME_UNOBSERVED_UNTIL_ORIGINAL_RETURN",
    attempt:a.attempt,activation:activation.pin,review:a.independent_review,
    preparation:prepared.pin,input:expected.input,evaluator:expected.evaluator,
    boundary:expected.boundary,planned_evaluator_calls:1,retries:0,
    original_4238:"CONSUMED_OUTCOME_UNOBSERVED_UNTOUCHED",
    started_utc:new Date().toISOString()
  };
  store("root_late_residual162_to69_execution_attempt",consumed);
  const consumedText=JSON.stringify(consumed,null,2)+"\n";
  const consumedPin=await publish("execution01/CONSUMED.json",consumedText);
  store("root_late_residual162_to69_execution_attempt",{...consumed,consumed_pin:consumedPin});
  const started=Date.now();
  let calls=0,returned=null,failure=null,retained=null;
  const retain=candidate=>{
    retained=candidate;
    store("root_late_residual162_to69_execution_original_candidate",candidate);
  };
  try {
    const evaluate=Function(source.text+";return lateResidual162Phase53Through69;")();
    calls=1;
    store("root_late_residual162_to69_execution_attempt",{...consumed,consumed_pin:consumedPin,
      status:"ORIGINAL_CALL_ENTERED_OUTCOME_UNOBSERVED",evaluator_calls:1});
    returned=evaluate(JSON.parse(input.text),retain);
  } catch(error) {
    failure=String(error?.message||error);
  }
  const observedMs=Date.now()-started;
  const originalText=returned?.text??retained?.text??null;
  const originalValue=returned?.result??retained?.result??null;
  let resultPin=null,resultHashError=null;
  const hashStarted=Date.now();
  if(typeof originalText==="string"){
    store("root_late_residual162_to69_execution_original_result",{text:originalText,pin:null,value:originalValue,status:"HASH_PENDING_ORIGINAL_RETAINED"});
    try {
      resultPin=pinResult(originalText);
      store("root_late_residual162_to69_execution_original_result",{text:originalText,pin:resultPin,value:originalValue,status:"RAW_PIN_COMPLETE"});
    } catch(error) {
      resultHashError=String(error?.message||error);
    }
  }
  const resultHashMs=Date.now()-hashStarted;
  const controlOk=failure===null&&resultHashError===null&&returned!==null&&
    returned.finalization_failure===null&&observedMs<=15000&&
    resultPin!==null&&resultPin.bytes<=134217728;
  const adopted=controlOk&&returned.adoptable===true;
  const status=adopted?"COMPLETE":
    controlOk?"PARTIAL_COMPLETED_RECORDS_RETAINED":"ORIGINAL_RETAINED_CONTROL_FAILURE";
  const receipt={
    schema:"p196-late162-phase53-through69-original-execution-v1",status,
    adopted_as_complete:adopted,consumed:consumedPin,activation:activation.pin,
    review:a.independent_review,preparation:prepared.pin,
    input:expected.input,evaluator:expected.evaluator,boundary:expected.boundary,
    result:resultPin,original_result_status:originalValue?.status??null,
    counts:originalValue?.counts??null,progress:originalValue?.progress??null,
    evaluator_calls:calls,observed_call_ms:observedMs,
    evaluator_ms:returned?.elapsed_ms??null,execution_error:failure,
    result_hash_error:resultHashError,result_hash_ms:resultHashMs,
    finalization_failure:returned?.finalization_failure??null,
    control_limits:{wall_ms:15000,result_bytes:134217728},
    candidate_retention_stage:retained?.stage??null,
    execution_environment:"functions V8; no host process/filesystem probe",
    RSS:"NOT_OBSERVED_NO_HOST_PROCESS",
    old_query_calls:0,native_calls:0,retries:0,retry_permitted:false,
    raw_publication:"Original candidate retained before this receipt; large-result publication is a separate lossless custody operation, never a new call."
  };
  const receiptText=JSON.stringify(receipt,null,2)+"\n",receiptPin=H.pin(receiptText);
  store("root_late_residual162_to69_execution_original_execution",{value:receipt,text:receiptText,pin:receiptPin});
  store("root_late_residual162_to69_execution_attempt",{...consumed,consumed_pin:consumedPin,
    status,evaluator_calls:calls,receipt:receiptPin,result:resultPin});
  await publish("execution01/EXECUTION.json",receiptText);
  return {status,receipt:receiptPin,result:resultPin,counts:receipt.counts,
    evaluator_calls:calls,retry_permitted:false};
}
