function executeQuery12TupleSource01Once(){
const key="original_query12_tuple_extraction01",g=load(key),cp=load("p196_query12_tuple_consumed_checkpoint_readback");
if(!g||g.status!=="CONSUMED_BEFORE_BODY"||g.consumed!==true||g.attempts!==1||g.invocations!==0||g.body_started||!cp?.exact)throw Error("Durable once-only tuple formatting intent required");
const H=eval("("+load("p196_hash_utf8_function")+")"),program=load("p196_query12_tuple_formatter_source01_text");
if(H(program).sha256!=="4b41c0c5a52d382a42ba2955eb3a67e79bb502a3654d049749214f1a1ae8e951"||H(program).bytes!==6437||g.formatter_sha256!==H(program).sha256)throw Error("Exact independently reviewed formatter required");
if(!g.peer||g.peer.status!=="PASS"||!g.peer.blob||!g.peer.sha256)throw Error("Independent source peer required");
for(const resultKey of ["p196_query12_tuple_first_result","p196_query12_tuple_first_result_text","p196_query12_tuple_first_result_identity"])if(load(resultKey)!==undefined)throw Error("Original tuple result already present: "+resultKey);
g.body_started=true;g.invocations=1;g.status="BODY_ENTERED";g.started_at=new Date().toISOString();store(key,g);
let result;const start=Date.now();
try{
const formatter=eval("("+program+")");
result=formatter(load("p196_query12_saved_raw_text"),load("p196_savedfive_raw_text"),load("p196_query12_tuple_data_template_source01_text"),load("p196_query12_tuple_definitions_source01_text"),load("p196_query12_tuple_pilot_source01_text"),H);
}catch(e){result={schema:"p196-query12-tuple-formatting-interruption.v1",status:"UNKNOWN",error:{name:String(e?.name||"Error"),message:String(e?.message||e),stack:String(e?.stack||"")},invocations:1,automatic_retry_permitted:false};}
store("p196_query12_tuple_first_result",result);const raw=JSON.stringify(result);store("p196_query12_tuple_first_result_text",raw);
const identity=H(raw),elapsed=Date.now()-start;store("p196_query12_tuple_first_result_identity",identity);
g.status="RETURNED";g.finished_at=new Date().toISOString();g.result_identity=identity;g.result_status=result.status;g.elapsed_ms=elapsed;
g.resource_limits={wall_ms:15000,result_bytes:4194304,source_bytes:1048576};
g.within_resource_limits=elapsed<=15000&&identity.bytes<=4194304;
g.no_adoptable_source=!g.within_resource_limits||result.status!=="FORMATTED_LITERAL_DATA_SOURCE_ONLY_UNCOMPILED";
store(key,g);
return {status:g.no_adoptable_source?"RETURNED_NO_ADOPTABLE_SOURCE":result.status,identity,elapsed_ms:elapsed,counts:result.counts,automatic_retry_permitted:false};
}