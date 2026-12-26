function executeQuery20W12ExclusionFormatterOnce(){
const key="query20_w12_exclusion_formatter01",g=load(key),cp=load("p196_query20_w12_exclusion_formatter_consumed_checkpoint"),P={"blob":"4b8d9a5e37e60b2b35c0ba9434049854ea4464cc","sha256":"522bcf8adb2d556725b77375361f88f0d873b0b3fa14598d32e8242fb304203b","bytes":9826},I={"blob":"54ebbe6a8df380fa41c6bafb792692584098c6a0","sha256":"1ea15989c76ee08aa61bd52d8a8ff6a906d45b842a7921e032bf07326711ce78","bytes":149414};
if(!g||g.status!=="CONSUMED_BEFORE_BODY"||g.consumed!==true||g.attempts!==1||g.invocations!==0||g.body_started||!cp?.exact)throw Error("Durable original formatter intent required");
for(const k of ["p196_query20_w12_exclusion_format_result","p196_query20_w12_exclusion_format_result_text","p196_query20_w12_exclusion_format_result_identity","p196_query20_w12_exclusion_format_exception"]){if(load(k)!==undefined)throw Error("Original formatter result exists");}
const H=eval("("+load("p196_hash_utf8_function")+")"),source=load("p196_query20_w12_exclusion_formatter_source01_text"),rawInput=load("p196_query20_w12_exclusion_formatter_input_text"),ps=H(source),pi=H(rawInput);
if(ps.sha256!==P.sha256||ps.bytes!==P.bytes||pi.sha256!==I.sha256||pi.bytes!==I.bytes||g.program.sha256!==P.sha256||g.input.sha256!==I.sha256)throw Error("Exact reviewed formatter bindings required");
g.status="BODY_ENTERED";g.body_started=true;g.invocations=1;g.started_at=new Date().toISOString();store(key,g);
let result;try{result=eval("("+source+")")(JSON.parse(rawInput),H);}catch(e){const exception={name:String(e?.name||"Error"),message:String(e?.message||e),stack:String(e?.stack||"")};store("p196_query20_w12_exclusion_format_exception",exception);result={schema:"p196-query20-w12-exclusion-formatter-interruption.v1",status:"UNKNOWN_NO_ADOPTABLE_SOURCE",reason:exception.message,automatic_retry_permitted:false};}
store("p196_query20_w12_exclusion_format_result",result);const raw=JSON.stringify(result);store("p196_query20_w12_exclusion_format_result_text",raw);const identity=H(raw);store("p196_query20_w12_exclusion_format_result_identity",identity);
g.within_result_limit=identity.bytes<=4000000;g.status=g.within_result_limit?"RETURNED":"RETURNED_OVER_LIMIT";g.finished_at=new Date().toISOString();g.result_status=result.status;g.result_identity=identity;store(key,g);
if(!g.within_result_limit)throw Error("First original result preserved over limit; no adoption or retry");
return{status:result.status,identity,source:result.source_identity,counts:result.counts};
}
