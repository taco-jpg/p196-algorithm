function executeQuery16LiteralOnce(){
const key="history159_query16_literal_extraction01";
const g=load(key),checkpoint=load("p196_query16_literal_consumed_checkpoint_readback");
if(!g||g.status!=="CONSUMED_BEFORE_BODY"||g.consumed!==true||g.attempts!==1||g.body_started||g.invocations!==0||!checkpoint?.exact)throw Error("durable consumed-one formatting guard required");
const H=eval("("+load("p196_hash_utf8_function")+")");
const formatterText=load("p196_query16_literal_formatter01_text");
const templateText=load("p196_query16_literal_template01_text");
if(H(formatterText).sha256!=="f8a5ae09c69b80a62d3062be6ba0d162c9ed3e6bd5de4799d2cb91a73b6886e5"||H(formatterText).bytes!==13803)throw Error("exact reviewed formatter required");
if(H(templateText).sha256!=="b2f3da002d04bd52bc5f963f52a1248c8ae828027f97221033b6cb8ee97e7dee"||H(templateText).bytes!==30777)throw Error("exact reviewed template required");
if(g.formatter_sha256!=="f8a5ae09c69b80a62d3062be6ba0d162c9ed3e6bd5de4799d2cb91a73b6886e5"||g.template_sha256!=="b2f3da002d04bd52bc5f963f52a1248c8ae828027f97221033b6cb8ee97e7dee"||g.input_result_sha256!=="430636be0facb5d3246256cf2ba6562a803a7af9c1aa7695add52ba766fa84f9")throw Error("consumed intent exact source/input bindings");
g.body_started=true;g.invocations=1;g.status="BODY_ENTERED";g.started_at=new Date().toISOString();store(key,g);
const started=Date.now();let result;
try{
 const formatter=eval("("+formatterText+")");
 result=formatter(
  load("p196_seventeen_twelve_low_one_actual_result_text"),
  load("p196_zero_filter_base_input_text"),
  load("p196_linked_six_actual_result_text"),
  load("p196_zero_filter_six_input_text"),
  templateText,s=>H(s).sha256);
}catch(e){
 const exception={name:String(e&&e.name||"Error"),message:String(e&&e.message||e),stack:String(e&&e.stack||"")};
 store("p196_query16_literal_first_exception",exception);
 result={schema:"p196-query16-literal-formatting-interruption-v1",status:"UNKNOWN",reason:exception.message,invocations:1,automatic_retry_permitted:false,no_adoptable_source:true};
}
store("p196_query16_literal_first_result",result);
const raw=JSON.stringify(result);store("p196_query16_literal_first_result_text",raw);
const identity=H(raw);store("p196_query16_literal_first_result_identity",identity);
const elapsed=Date.now()-started;
g.status="RETURNED";g.finished_at=new Date().toISOString();g.result_identity=identity;g.result_status=result.status;g.elapsed_ms=elapsed;
g.resource_limits={wall_ms:15000,result_bytes:1048576,source_bytes:100000};
g.within_resource_limits=elapsed<=15000&&identity.bytes<=1048576&&(result.source_bytes===undefined||result.source_bytes<=100000);
g.no_adoptable_source=!g.within_resource_limits||result.status!=="FORMATTED_SAVED_LITERAL_ONLY_NOT_COMPILED";
store(key,g);
return{status:g.no_adoptable_source?"RETURNED_NO_ADOPTABLE_SOURCE":result.status,identity,period:result.period,audits:result.source_public_audits?.length,source_sha256:result.source_sha256,source_bytes:result.source_bytes,elapsed_ms:elapsed,automatic_retry_permitted:false};
}
