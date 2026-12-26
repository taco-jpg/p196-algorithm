function executeQuery21W12ExclusionFormatterOnce(){
const key="query21_w12_exclusion_formatter01",g=load(key),cp=load("p196_query21_w12_exclusion_formatter_consumed_checkpoint"),P={"blob":"81335c45bac171aad371a11182365660855351c4","sha256":"71b0b562bcaffb02f9104e9b66629d1d86a934b600b46c200c9e58a3f3e873c1","bytes":9903},I={"blob":"df301fcbadcfcd3f625aa1f90bf4824399372d1b","sha256":"d1005311ead8a49e8c434d194325f4043a6c5df4cb348a9810b7dc1be0d00f71","bytes":45781};
if(!g||g.status!=="CONSUMED_BEFORE_BODY"||g.consumed!==true||g.attempts!==1||g.invocations!==0||g.body_started||!cp?.exact)throw Error("Durable original formatter intent required");
for(const k of ["p196_query21_w12_exclusion_format_result","p196_query21_w12_exclusion_format_result_text","p196_query21_w12_exclusion_format_result_identity","p196_query21_w12_exclusion_format_exception"]){if(load(k)!==undefined)throw Error("Original formatter result exists");}
const H=eval("("+load("p196_hash_utf8_function")+")"),source=load("p196_query21_w12_exclusion_formatter_source01_text"),rawInput=load("p196_query21_w12_exclusion_formatter_input_text"),ps=H(source),pi=H(rawInput);
if(ps.sha256!==P.sha256||ps.bytes!==P.bytes||pi.sha256!==I.sha256||pi.bytes!==I.bytes||g.program.sha256!==P.sha256||g.input.sha256!==I.sha256)throw Error("Exact reviewed formatter bindings required");
g.status="BODY_ENTERED";g.body_started=true;g.invocations=1;g.started_at=new Date().toISOString();store(key,g);
let result;try{result=eval("("+source+")")(JSON.parse(rawInput),H);}catch(e){const exception={name:String(e?.name||"Error"),message:String(e?.message||e),stack:String(e?.stack||"")};store("p196_query21_w12_exclusion_format_exception",exception);result={schema:"p196-query21-w12-exclusion-formatter-interruption.v1",status:"UNKNOWN_NO_ADOPTABLE_SOURCE",reason:exception.message,automatic_retry_permitted:false};}
store("p196_query21_w12_exclusion_format_result",result);const raw=JSON.stringify(result);store("p196_query21_w12_exclusion_format_result_text",raw);const identity=H(raw);store("p196_query21_w12_exclusion_format_result_identity",identity);
g.within_result_limit=identity.bytes<=4000000;g.status=g.within_result_limit?"RETURNED":"RETURNED_OVER_LIMIT";g.finished_at=new Date().toISOString();g.result_status=result.status;g.result_identity=identity;store(key,g);
if(!g.within_result_limit)throw Error("First original result preserved over limit; no adoption or retry");
return{status:result.status,identity,source:result.source_identity,counts:result.counts};
}
