function executeSeventeenTwelveLowOneOnce(){
const key="history159_seventeen_twelve_low_one_execution01";
const g=load(key),checkpoint=load("p196_seventeen_twelve_low_one_consumed_checkpoint_readback");
if(!g||g.status!=="CONSUMED_BEFORE_BODY"||g.consumed!==true||g.attempts!==1||g.body_started||g.invocations!==0||!checkpoint?.exact)throw Error("durable consumed-one guard required");
const H=eval("("+load("p196_hash_utf8_function")+")");
const program=load("p196_seventeen_twelve_low_one_query_source01_text");
if(H(program).sha256!=="89a4c5cf12348163005925c5ce5178ce95b2b5077f23026341c7b7ebd69098aa"||H(program).bytes!==60127)throw Error("exact reviewed query16 program");
if(g.program_sha256!=="89a4c5cf12348163005925c5ce5178ce95b2b5077f23026341c7b7ebd69098aa")throw Error("consumed intent must bind exact program");
const rawBundle=load("p196_seventeen_twelve_low_one_actual_bundle_text");
if(!g.acceptance_bundle||H(rawBundle).sha256!==g.acceptance_bundle.sha256||g.acceptance_bundle.status!=="ACTUAL_ACCEPTED_SOURCE_OBJECT_RECEIPTS_REVIEWED")throw Error("exact actual acceptance bundle");
g.body_started=true;g.invocations=1;g.status="BODY_ENTERED";g.started_at=new Date().toISOString();store(key,g);
let result;
try{
 const mod=eval(program+"\nsavedFifteenthSeventeenTwelveLowOneModule()");
 result=mod.refine([
  load("p196_zero_filter_base_input_text"),load("p196_zero_filter_six_input_text"),
  load("p196_binary04_actual_result_text"),load("p196_zero_actual_result_text"),
  load("p196_eighth_actual_result_text"),load("p196_ninth_actual_result_text"),
  load("p196_tenth_actual_result_text"),load("p196_linked_six_actual_result_text"),
  load("p196_two_eight_actual_result_text"),load("p196_ten_row_gap_actual_result_text"),
  load("p196_seventeen_ten_row_actual_result_text"),
  load("p196_eight_eight_ten_row_actual_result_text")
 ],JSON.parse(rawBundle));
}catch(e){
 const exception={name:String(e&&e.name||"Error"),message:String(e&&e.message||e),stack:String(e&&e.stack||"")};
 store("p196_seventeen_twelve_low_one_first_exception",exception);
 result={schema:"p196-seventeen-twelve-low-one-query-driver-interruption-v1",status:"UNKNOWN",reason:exception.message,invocations:1,automatic_retry_permitted:false,no_adoptable_adjacency:true};
}
store("p196_seventeen_twelve_low_one_actual_result",result);
const raw=JSON.stringify(result);store("p196_seventeen_twelve_low_one_actual_result_text",raw);
const identity=H(raw);store("p196_seventeen_twelve_low_one_actual_result_identity",identity);
g.status="RETURNED";g.finished_at=new Date().toISOString();g.result_status=result.status;g.result_identity=identity;store(key,g);
return{status:result.status,identity,product_nodes:result.product_nodes,remaining_product_transitions:result.remaining_product_transitions,cuts:result.rejected_transitions,cuts_by_column:result.cuts_by_column,cycle_length:result.analysis?.cycle?.length,rank:!!result.analysis?.rank,reason:result.reason};
}
