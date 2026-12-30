async function runRemaining22Phase36Through45Once(activationPin) {
  "use strict";
  const expected={"input":{"git_blob":"1e8f9d7431526852e06b1a45269c552c3b961a46","bytes":71232,"sha256":"079a86e850b9d7856940c7c1ac65d4a6f4245d6ad1d1fd9dba7a55e022cd4c50"},"evaluator":{"git_blob":"f80db9aeb16fced90060407a97f7354c06901540","bytes":11852,"sha256":"0c44616209ab11d2d21c654a20dc9874b2535e0d1ecf0af9f45bc73a900d29ea"},"boundary":{"git_blob":"04dcf3e5e73aefe41f629cf9b10504c75526de5c","bytes":5022,"sha256":"fb26f776d2ab19a585afe0693a85a2fc301059f358c3056cd806f8923a7a4811"},"hashing":{"git_blob":"1ebd84ae81299219fea7e7bff27531a869190d82","bytes":3091,"sha256":"36dea9354deb15d4c6b5c0fa7de94d823f0bfd355c6156d6f539180ca44cba1c"}};
  const repository="taco-jpg/p196-algorithm";
  const hashingText=load("frontier_integrity_source_recovered");
  if(typeof hashingText!=="string")throw Error("HASH_SOURCE_MISSING");
  const H=Function(hashingText+";return frontierIntegrity();")();
  const same=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
  const need=(b,m)=>{if(!b)throw Error(m);};
  const fullPin=p=>p&&/^[0-9a-f]{40}$/.test(p.git_blob)&&
    Number.isSafeInteger(p.bytes)&&p.bytes>0&&/^[0-9a-f]{64}$/.test(p.sha256);
  need(same(H.pin(hashingText),expected.hashing),"HASH_SOURCE_PIN");
  const getRecord=(key,pin)=>{
    const r=load(key);need(r&&typeof r.text==="string"&&same(r.pin,pin)&&same(H.pin(r.text),pin),"FROZEN_BINDING:"+key);
    return r;
  };
  const input=getRecord("frontier_phase36_late_input",expected.input);
  const source=getRecord("frontier_phase36_late_evaluator",expected.evaluator);
  const boundary=getRecord("frontier_phase36_late_boundary",expected.boundary);
  const prepared=load("frontier_phase36_late_preparation");
  need(prepared&&prepared.remote_full_readback&&fullPin(prepared.pin),"PREPARATION_NOT_DURABLE");
  const activation=load("frontier_phase36_late_activation");
  need(typeof activationPin==="string"&&/^[0-9a-f]{40}$/.test(activationPin)&&
    activation&&typeof activation.text==="string"&&same(H.pin(activation.text),activation.pin)&&
    activation.pin.git_blob===activationPin,"ACTIVATION_PIN");
  const a=JSON.parse(activation.text);
  need(a.schema==="p196-remaining22-phase36-through45-activation-v1"&&a.ready===true&&
    a.attempt==="remaining22-phase36-through45-execution01"&&
    same(a.input,expected.input)&&same(a.evaluator,expected.evaluator)&&
    same(a.boundary,expected.boundary)&&same(a.preparation,prepared.pin)&&
    fullPin(a.independent_review)&&a.authorized_evaluator_calls===1&&
    a.old_query_calls===0&&a.native_calls===0,"ROOT_RELEASE_REQUIRED");
  need(!load("frontier_phase36_late_attempt"),"ATTEMPT_ALREADY_CONSUMED");
  const reviewRead=await tools.mcp__codex_apps__github_fetch_blob({
    repository_full_name:repository,blob_sha:a.independent_review.git_blob});
  const reviewText=reviewRead.structuredContent?.content;
  need(typeof reviewText==="string"&&same(H.pin(reviewText),a.independent_review),"INDEPENDENT_REVIEW_READBACK");
  store("frontier_phase36_late_review_at_activation",{text:reviewText,pin:a.independent_review});
  const publish=async(path,text)=>{
    const pin=H.pin(text),ledger=load("frontier_phase36_late_execution_publication")||[];
    ledger.push({path,pin,status:"CREATE_REQUEST_NOT_YET_OBSERVED"});
    store("frontier_phase36_late_execution_publication",ledger);
    const created=await tools.mcp__codex_apps__github_create_blob({
      repository_full_name:repository,encoding:"utf-8",content:text});
    need(created.structuredContent?.sha===pin.git_blob,"CREATE_PIN:"+path);
    ledger[ledger.length-1].status="CREATED_READBACK_PENDING";
    store("frontier_phase36_late_execution_publication",ledger);
    const read=await tools.mcp__codex_apps__github_fetch_blob({
      repository_full_name:repository,blob_sha:pin.git_blob});
    need(read.structuredContent?.content===text,"COMPLETE_READBACK:"+path);
    ledger[ledger.length-1].status="REMOTE_FULL_READBACK";
    store("frontier_phase36_late_execution_publication",ledger);
    return pin;
  };
  const consumed={
    schema:"p196-remaining22-phase36-through45-consumed-v1",
    status:"CONSUMED_OUTCOME_UNOBSERVED_UNTIL_ORIGINAL_RETURN",
    attempt:a.attempt,activation:activation.pin,review:a.independent_review,
    preparation:prepared.pin,input:expected.input,evaluator:expected.evaluator,
    boundary:expected.boundary,planned_evaluator_calls:1,retries:0,
    original_4238:"CONSUMED_OUTCOME_UNOBSERVED_UNTOUCHED",
    started_utc:new Date().toISOString()
  };
  store("frontier_phase36_late_attempt",consumed);
  const consumedText=JSON.stringify(consumed,null,2)+"\n";
  const consumedPin=await publish("execution01/CONSUMED.json",consumedText);
  store("frontier_phase36_late_attempt",{...consumed,consumed_pin:consumedPin});
  const started=Date.now();
  let calls=0,returned=null,failure=null,retained=null;
  const retain=candidate=>{
    retained=candidate;
    store("frontier_phase36_late_original_candidate",candidate);
  };
  try {
    const evaluate=Function(source.text+";return remaining22Phase36Through45;")();
    calls=1;
    store("frontier_phase36_late_attempt",{...consumed,consumed_pin:consumedPin,
      status:"ORIGINAL_CALL_ENTERED_OUTCOME_UNOBSERVED",evaluator_calls:1});
    returned=evaluate(JSON.parse(input.text),retain);
  } catch(error) {
    failure=String(error?.message||error);
  }
  const observedMs=Date.now()-started;
  const originalText=returned?.text??retained?.text??null;
  const originalValue=returned?.result??retained?.result??null;
  let resultPin=null;
  if(typeof originalText==="string"){
    resultPin=H.pin(originalText);
    store("frontier_phase36_late_original_result",{text:originalText,pin:resultPin,value:originalValue});
  }
  const controlOk=failure===null&&returned!==null&&
    returned.finalization_failure===null&&observedMs<=15000&&
    resultPin!==null&&resultPin.bytes<=134217728;
  const adopted=controlOk&&returned.adoptable===true;
  const status=adopted?"COMPLETE":
    controlOk?"PARTIAL_COMPLETED_RECORDS_RETAINED":"ORIGINAL_RETAINED_CONTROL_FAILURE";
  const receipt={
    schema:"p196-remaining22-phase36-through45-original-execution-v1",status,
    adopted_as_complete:adopted,consumed:consumedPin,activation:activation.pin,
    review:a.independent_review,preparation:prepared.pin,
    input:expected.input,evaluator:expected.evaluator,boundary:expected.boundary,
    result:resultPin,original_result_status:originalValue?.status??null,
    counts:originalValue?.counts??null,progress:originalValue?.progress??null,
    evaluator_calls:calls,observed_call_ms:observedMs,
    evaluator_ms:returned?.elapsed_ms??null,execution_error:failure,
    finalization_failure:returned?.finalization_failure??null,
    control_limits:{wall_ms:15000,result_bytes:134217728},
    candidate_retention_stage:retained?.stage??null,
    execution_environment:"functions V8; no host process/filesystem probe",
    RSS:"NOT_OBSERVED_NO_HOST_PROCESS",
    old_query_calls:0,native_calls:0,retries:0,retry_permitted:false,
    raw_publication:"Original candidate retained before this receipt; large-result publication is a separate lossless custody operation, never a new call."
  };
  const receiptText=JSON.stringify(receipt,null,2)+"\n",receiptPin=H.pin(receiptText);
  store("frontier_phase36_late_original_execution",{value:receipt,text:receiptText,pin:receiptPin});
  store("frontier_phase36_late_attempt",{...consumed,consumed_pin:consumedPin,
    status,evaluator_calls:calls,receipt:receiptPin,result:resultPin});
  await publish("execution01/EXECUTION.json",receiptText);
  return {status,receipt:receiptPin,result:resultPin,counts:receipt.counts,
    evaluator_calls:calls,retry_permitted:false};
}
