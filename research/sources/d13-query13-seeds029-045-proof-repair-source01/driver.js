function runQuery13SeedRepair029To045Source01() {
  "use strict";
  const GUARD="p196_query13_seed029_045_format_guard01";
  const SOURCE="p196_query13_seed029_045_formatter_source01";
  const INPUT="p196_query13_seed029_045_input_source01";
  const RESULT="p196_query13_seed029_045_first_result01";
  const RESULT_ID="p196_query13_seed029_045_first_result01_identity";
  const EXPECTED_SOURCE={"blob":"b6daa8bd6ff85cebba8719ac0cc1fbded6166a97","sha256":"20c906c677a94659682e20a9a5cbd4e61a3bc3ca7fc1dcf4231a8df82cfbf8a7","bytes":26726};
  const EXPECTED_INPUT={"blob":"f116772e11b364a30eda5112b5e3be1fc8a43c8b","sha256":"98f159e8aabc716f673e9a257751149665129a8ababbefb5c7fd2b876e28d847","bytes":1275099};
  const check=(ok,message)=>{if(!ok)throw Error(message);};
  const same=(a,b)=>a&&b&&["blob","sha256","bytes"].every(k=>a[k]===b[k]);
  const guard=load(GUARD);
  check(guard && guard.schema==="p196-query13-seed029-045-once-guard-v1","fresh root-installed guard");
  check(guard.status==="CONSUMED_BEFORE_INVOCATION" && guard.invocations===1 && guard.driver_entries===0 && guard.body_entries===0,"one consumed intent, never-entered driver/body");
  check(same(guard.generator,EXPECTED_SOURCE) && same(guard.input,EXPECTED_INPUT),"guard exact input/source identities");
  check(load(RESULT)===undefined && load(RESULT_ID)===undefined,"first result absent");
  store(GUARD,{...guard,status:"DRIVER_ENTERED",driver_entries:1});
  let bodyEntered=false;
  try {
    const hashSource=load("p196_hash_utf8_function");
    check(typeof hashSource==="string","existing exact hash utility present");
    const hashText=eval("("+hashSource+")");
    const source=load(SOURCE),rawInput=load(INPUT);
    check(typeof source==="string" && typeof rawInput==="string","frozen raw inputs present");
    const hs=hashText(source),hi=hashText(rawInput);
    check(hs.sha256===EXPECTED_SOURCE.sha256 && hs.bytes===EXPECTED_SOURCE.bytes,"formatter source exact");
    check(hi.sha256===EXPECTED_INPUT.sha256 && hi.bytes===EXPECTED_INPUT.bytes,"input bundle exact");
    const input=JSON.parse(rawInput);
    check(input.schema==="p196-query13-seeds029-045-proof-repair-input-v1","exact input schema");
    const formatter=(new Function("return ("+source+"\n);"))();
    check(typeof formatter==="function","inert factory produced one formatter");
    bodyEntered=true;
    store(GUARD,{...load(GUARD),status:"BODY_ENTERED",body_entries:1});
    const result=formatter(input,hashText);
    const raw=JSON.stringify(result,null,2)+"\n";
    check(load(RESULT)===undefined,"first result still absent");
    store(RESULT,raw);
    const identity=hashText(raw);
    store(RESULT_ID,identity);
    check(result.schema==="p196-query13-seeds029-045-proof-repair-result-v1" && result.status==="SOURCE_GENERATED_NATIVE_PENDING","source-only first result schema");
    check(result.modules.length===17 && result.counts.new_audits===17 && result.counts.original_seed_propositions===272,"exact result cohort");
    store(GUARD,{...load(GUARD),status:"RETURNED",result_key:RESULT,result_identity:identity,returned:1,body_entries:1,native_acceptance:null});
    return {status:"RETURNED",guard_key:GUARD,result_key:RESULT,result_identity:identity,sources:17,audits:17,packed_steps:1360,column_steps:4080,native_acceptance:null};
  } catch(error) {
    const g=load(GUARD);
    store(GUARD,{...g,status:bodyEntered?"FAILED_AFTER_BODY_ENTRY":"FAILED_BEFORE_BODY_ENTRY",error:String(error),result_key:load(RESULT)===undefined?null:RESULT,returned:0,retry_permitted:false});
    throw error;
  }
}
