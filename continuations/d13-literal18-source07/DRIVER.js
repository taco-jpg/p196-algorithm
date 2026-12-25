function executeQuery18LiteralSource07Once(){
const key="history159_query18_literal_extraction02";
const g=load(key),checkpoint=load("p196_query18_literal07_consumed_checkpoint_readback");
if(!g||g.status!=="CONSUMED_BEFORE_BODY"||g.consumed!==true||g.attempts!==1||g.body_started||g.invocations!==0||!checkpoint?.exact)throw Error("durable consumed-one formatting guard required");
const H=eval("("+load("p196_hash_utf8_function")+")");
const formatterText=load("p196_query18_literal_formatter07_text");
const templateText=load("p196_query18_literal_template02_text");
if(H(formatterText).sha256!=="f22aefa762e61605de0850f7fa8f419808b8ad1bb8e873d4da852d42e22c51d0"||H(formatterText).bytes!==26025)throw Error("exact reviewed formatter required");
if(H(templateText).sha256!=="e9ea4e07b35d582ec7f2c0617ed88aa046e29bcfb02f180145264393bc2572b5"||H(templateText).bytes!==37651)throw Error("exact reviewed template required");
if(g.formatter_sha256!=="f22aefa762e61605de0850f7fa8f419808b8ad1bb8e873d4da852d42e22c51d0"||g.template_sha256!=="e9ea4e07b35d582ec7f2c0617ed88aa046e29bcfb02f180145264393bc2572b5")throw Error("consumed intent exact source/input bindings");
const bindingText=load("p196_query18_literal07_bound_input_text");
if(typeof bindingText!=="string"||H(bindingText).bytes>32768||H(bindingText).sha256!==g.bound_input_sha256||H(bindingText).bytes!==g.bound_input_bytes)throw Error("exact future binding in consumed intent required");
const binding=JSON.parse(bindingText);
if(binding.status!=="BOUND_ORIGINAL_RETURNED_QUERY18_AND_ACTUAL_PREREQUISITES"||binding.result?.sha256!==g.input_result_sha256||binding.actual_acceptance?.sha256!==g.actual_acceptance_sha256)throw Error("actual result and prerequisite bindings required");
g.body_started=true;g.invocations=1;g.status="BODY_ENTERED";g.started_at=new Date().toISOString();store(key,g);
const started=Date.now();let result;
try{
 const formatter=eval("("+formatterText+")");
 result=formatter(
  load("p196_four_six_eighteen_actual_result_text"),
  load("p196_zero_filter_base_input_text"),
  load("p196_linked_six_actual_result_text"),
  load("p196_zero_filter_six_input_text"),
  templateText,s=>H(s).sha256,bindingText,
  load("p196_query18_actual_acceptance_bundle_text"));
}catch(e){
 const exception={name:String(e&&e.name||"Error"),message:String(e&&e.message||e),stack:String(e&&e.stack||"")};
 store("p196_query18_literal07_first_exception",exception);
 result={schema:"p196-query18-literal-formatting-interruption-v1",status:"UNKNOWN",reason:exception.message,invocations:1,automatic_retry_permitted:false,no_adoptable_source:true};
}
store("p196_query18_literal07_first_result",result);
const raw=JSON.stringify(result);store("p196_query18_literal07_first_result_text",raw);
const identity=H(raw);store("p196_query18_literal07_first_result_identity",identity);
const elapsed=Date.now()-started;
g.status="RETURNED";g.finished_at=new Date().toISOString();g.result_identity=identity;g.result_status=result.status;g.elapsed_ms=elapsed;
g.resource_limits={wall_ms:15000,result_bytes:1048576,source_bytes:100000};
g.within_resource_limits=elapsed<=15000&&identity.bytes<=1048576&&(result.source_bytes===undefined||result.source_bytes<=100000);
g.no_adoptable_source=!g.within_resource_limits||result.status!=="FORMATTED_SAVED_LITERAL_ONLY_NOT_COMPILED";
store(key,g);
return{status:g.no_adoptable_source?"RETURNED_NO_ADOPTABLE_SOURCE":result.status,identity,period:result.period,audits:result.source_public_audits?.length,source_sha256:result.source_sha256,source_bytes:result.source_bytes,elapsed_ms:elapsed,automatic_retry_permitted:false};
}
