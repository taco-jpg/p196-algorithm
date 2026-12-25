function generateThirteenSixEighteenLowSixZeroOnce(){
 "use strict";
 const key="query18_column_low6_zero_lean_generation01",g=load(key);
 const cp=load("p196_query18_column_low6_zero_generation_consumed_checkpoint_readback");
 const out="p196_query18_column_low6_zero_generation_";
 if(!g||g.status!=="CONSUMED_BEFORE_BODY"||g.consumed!==true||
    g.attempts!==1||g.body_started||g.invocations!==0||
    g.automatic_retry_permitted!==false||!cp?.exact||
    cp.guard_key!==key||cp.checkpoint!==g.consumed_checkpoint||
    !/^[0-9a-f]{40}$/.test(cp.checkpoint))
   throw Error("One exact durable fresh consumed guard required");
 if(load(out+"first_result")!==undefined||load(out+"first_result_text")!==undefined)
   throw Error("An original first result already exists");
 const H=eval("("+load("p196_hash_utf8_function")+")");
 const src=load("p196_query18_column_low6_zero_generator03_text");
 const raw=load("p196_query18_column_low6_zero_original_result_text");
 const prior=load("p196_query18_column_prior_generation_original_result_text");
 const rules=load("p196_query18_column_rules01_text");
 const accepted=load("p196_query18_column_support_actual_acceptance_text");
 function exact(text,sha256,bytes,label){
  if(typeof text!=="string")throw Error("Missing original "+label);
  const h=H(text);
  if(h.sha256!==sha256||h.bytes!==bytes)throw Error("Exact original "+label+" required");
 }
 exact(src,"8df3e59f9f574a8a096ac76fe3544bf1d3584dd994ede33dbfa3d11b9f7f4800",41410,"reviewed generator");
 if(g.generator?.blob!=="7df8446fc966ed5fd65c61b936cb6a10e9b67552"||g.generator?.sha256!=="8df3e59f9f574a8a096ac76fe3544bf1d3584dd994ede33dbfa3d11b9f7f4800"||g.generator?.bytes!==41410)
   throw Error("Consumed generator binding mismatch");
 exact(raw,"90bf156b8c7839571af517572bf7e0778b9b416c02acbc330214bf55a2081fe4",414212,"UNSAT203 diagnostic result");
 exact(prior,"ea16605d3b86f60b68e2703579a44e7adc521e09acd8b5194460a897cb810550",4842551,"prior generated finite catalogue");
 exact(rules,"dede28f4f1089fb98edfe95bd003527a1ac3b63e76df5cdd2a9aca2cc5203b10",2652,"foundation source");
 const a=g.prerequisite_bundle;
 if(!a||!/^[0-9a-f]{40}$/.test(a.blob)||!/^[0-9a-f]{64}$/.test(a.sha256)||
    !Number.isSafeInteger(a.bytes)||a.bytes<=0||
    g.prerequisite_review_status!=="ACTUAL_ACCEPTED_SOURCE_OBJECT_RECEIPTS_REVIEWED")
   throw Error("Original nine-entry acceptance must be reviewed and bound");
 exact(accepted,a.sha256,a.bytes,"actual nine-entry/503-audit native bundle");
 g.status="BODY_ENTERED";g.body_started=true;g.invocations=1;
 g.started_at=new Date().toISOString();store(key,g);
 const start=Date.now();let result;
 try{
  result=eval("("+src+")")(JSON.parse(raw),JSON.parse(prior),JSON.parse(accepted),H);
 }catch(e){
  const exception={name:String(e?.name||"Error"),message:String(e?.message||e),stack:String(e?.stack||"")};
  store(out+"first_exception",exception);
  result={schema:"p196-query18-column-low6-zero-generation-interruption-v1",
   status:"FAILED_GENERATION",reason:exception.message,
   automatic_retry_permitted:false,lean_verified:false};
 }
 store(out+"first_result",result);
 const firstRaw=JSON.stringify(result);store(out+"first_result_text",firstRaw);
 const identity=H(firstRaw);store(out+"first_result_identity",identity);
 g.status="RETURNED";g.finished_at=new Date().toISOString();
 g.result_identity=identity;g.result_status=result.status;
 g.elapsed_ms=Date.now()-start;g.within_result_limit=identity.bytes<=16777216;
 g.automatic_retry_permitted=false;store(key,g);
 return {status:result.status,identity,counts:result.counts,
  elapsed_ms:g.elapsed_ms,within_result_limit:g.within_result_limit,
  lean_verified:false};
}
