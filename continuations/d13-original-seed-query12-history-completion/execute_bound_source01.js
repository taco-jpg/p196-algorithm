function executeOriginal2911HistoryCompletionOnce(){
"use strict";
const key="original2911_history_completion_format01",g=load(key),cp=load("p196_history_completion_consumed_checkpoint_readback");
if(!g||g.status!=="CONSUMED_BEFORE_BODY"||g.consumed!==true||g.attempts!==1||g.invocations!==0||g.body_started||!cp?.exact)throw Error("Exact durable consumed-one history formatter guard required");
const H=eval("("+load("p196_hash_utf8_function")+")");
const program=load("p196_history_completion_formatter_text"),rawInput=load("p196_history_completion_bound_input_text");
const pi=H(program),bi=H(rawInput);
if(pi.sha256!=="7732ea062be09545e9a2f5cc142227494bd91c135ba447a0b6e203730a521a49"||pi.bytes!==5082||g.formatter_sha256!==pi.sha256)throw Error("Exact reviewed original history formatter required");
if(bi.sha256!=="3f7d86ef28ed5b0783c5698794cc3857409951a7408adc15870afd844bee96c4"||bi.bytes!==3336||g.input_sha256!==bi.sha256||g.input_bytes!==bi.bytes)throw Error("Exact original accepted history input required");
const spec=JSON.parse(rawInput);
if(spec.status!=="ACTUAL_PILOT_ACCEPTED"||spec.acceptance_identity.sha256!==g.acceptance_sha256||spec.root_review.sha256!==g.root_actual_review_sha256)throw Error("Original actual acceptance and root review binding required");
g.status="BODY_ENTERED";g.body_started=true;g.invocations=1;g.started_at=new Date().toISOString();store(key,g);
const start=Date.now();let result;
try{result=eval("("+program+")")(spec);}
catch(e){const exception={name:String(e?.name||"Error"),message:String(e?.message||e),stack:String(e?.stack||"")};store("p196_history_completion_first_exception",exception);result={schema:"p196-history-completion-interruption-v1",status:"UNKNOWN",reason:exception.message,automatic_retry_permitted:false,no_adoptable_source:true};}
store("p196_history_completion_first_result",result);
const raw=JSON.stringify(result);store("p196_history_completion_first_result_text",raw);const id=H(raw);store("p196_history_completion_first_result_identity",id);
g.status="RETURNED";g.finished_at=new Date().toISOString();g.result_identity=id;g.result_status=result.status;g.elapsed_ms=Date.now()-start;
g.resource_limits={wall_ms:15000,result_bytes:524288,source_bytes:150000,targets:90,audits:92};
const sourceBytes=Array.isArray(result.modules)?result.modules.reduce((n,m)=>n+H(m.source).bytes,0):0;
g.within_resource_limits=g.elapsed_ms<=15000&&id.bytes<=524288&&sourceBytes<=150000;
g.no_adoptable_source=!g.within_resource_limits||result.status!=="SOURCE_ONLY_NATIVE_PENDING"||result.modules?.length!==90||result.modules.reduce((n,m)=>n+m.endpoints.length,0)!==92;
store(key,g);
return{status:g.no_adoptable_source?"RETURNED_NO_ADOPTABLE_SOURCE":result.status,identity:id,targets:result.modules?.length,audits:result.modules?.reduce((n,m)=>n+m.endpoints.length,0),source_bytes:sourceBytes,elapsed_ms:g.elapsed_ms,automatic_retry_permitted:false};
}
