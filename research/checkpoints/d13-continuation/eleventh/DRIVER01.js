function executeLinkedSixOnce(){
const key="history159_linked_six_execution01";
const g=load(key);
if(!g||g.status!=="CONSUMED_BEFORE_BODY"||g.body_started||g.invocations!==0||!load("p196_linked_six_consumed_checkpoint_readback")?.exact)throw Error("durable consumed guard required");
const H=eval("("+load("p196_hash_utf8_function")+")");
const program=load("p196_linked_six_query_source01_text");
if(H(program).sha256!=="76cc4833645b360d74e95243da832e643a998dacc061740aa217b9952cbd7f1e")throw Error("exact reviewed program");
const rawBundle=load("p196_linked_six_actual_bundle_text");
if(H(rawBundle).sha256!==g.acceptance_bundle.sha256)throw Error("exact actual acceptance bundle");
g.body_started=true;g.invocations=1;g.status="BODY_ENTERED";g.started_at=new Date().toISOString();store(key,g);
let result;
try{
const mod=eval(program+"\nsavedTenthLinkedSixFilterModule()");
result=mod.refine([
 load("p196_zero_filter_base_input_text"),load("p196_zero_filter_six_input_text"),
 load("p196_binary04_actual_result_text"),load("p196_zero_actual_result_text"),
 load("p196_eighth_actual_result_text"),load("p196_ninth_actual_result_text"),
 load("p196_tenth_actual_result_text")],JSON.parse(rawBundle));
}catch(e){result={schema:"p196-linked-six-query-driver-interruption-v1",status:"UNKNOWN",reason:String(e&&e.message||e),invocations:1,automatic_retry_permitted:false};}
const raw=JSON.stringify(result);store("p196_linked_six_actual_result",result);store("p196_linked_six_actual_result_text",raw);
const identity=H(raw);store("p196_linked_six_actual_result_identity",identity);
g.status="RETURNED";g.finished_at=new Date().toISOString();g.result_status=result.status;g.result_identity=identity;store(key,g);
return{status:result.status,identity,product_nodes:result.product_nodes,remaining_product_transitions:result.remaining_product_transitions,cuts:result.rejected_transitions,cuts_by_column:result.cuts_by_column,linked_case_count:result.linked_case_count,negative_cases:result.negative_case_ids?.length,cycle_length:result.analysis?.cycle?.length,rank:!!result.analysis?.rank,reason:result.reason};
}
