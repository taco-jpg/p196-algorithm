function executeEightEightTenRowOnce(){
const key="history159_eight_eight_ten_row_execution01";
const g=load(key),checkpoint=load("p196_eight_eight_ten_row_consumed_checkpoint_readback");
if(!g||g.status!=="CONSUMED_BEFORE_BODY"||g.consumed!==true||g.attempts!==1||g.body_started||g.invocations!==0||!checkpoint?.exact)throw Error("durable consumed-one guard required");
const H=eval("("+load("p196_hash_utf8_function")+")");
const program=load("p196_eight_eight_ten_row_query_source01_text");
if(H(program).sha256!=="8b290967b0641e74efceb2b286695db3beddb6e4816919636240c18145977b72"||H(program).bytes!==58578)throw Error("exact reviewed query15 program");
if(g.program_sha256!=="8b290967b0641e74efceb2b286695db3beddb6e4816919636240c18145977b72")throw Error("consumed intent must bind exact program");
const rawBundle=load("p196_eight_eight_ten_row_actual_bundle_text");
if(!g.acceptance_bundle||H(rawBundle).sha256!==g.acceptance_bundle.sha256||g.acceptance_bundle.status!=="ACTUAL_ACCEPTED_SOURCE_OBJECT_RECEIPTS_REVIEWED")throw Error("exact actual acceptance bundle");
g.body_started=true;g.invocations=1;g.status="BODY_ENTERED";g.started_at=new Date().toISOString();store(key,g);
let result;
try{
 const mod=eval(program+"\nsavedFourteenthEightEightTenRowModule()");
 result=mod.refine([
  load("p196_zero_filter_base_input_text"),load("p196_zero_filter_six_input_text"),
  load("p196_binary04_actual_result_text"),load("p196_zero_actual_result_text"),
  load("p196_eighth_actual_result_text"),load("p196_ninth_actual_result_text"),
  load("p196_tenth_actual_result_text"),load("p196_linked_six_actual_result_text"),
  load("p196_two_eight_actual_result_text"),load("p196_ten_row_gap_actual_result_text"),
  load("p196_seventeen_ten_row_actual_result_text")
 ],JSON.parse(rawBundle));
}catch(e){
 const exception={name:String(e&&e.name||"Error"),message:String(e&&e.message||e),stack:String(e&&e.stack||"")};
 store("p196_eight_eight_ten_row_first_exception",exception);
 result={schema:"p196-eight-eight-ten-row-query-driver-interruption-v1",status:"UNKNOWN",reason:exception.message,invocations:1,automatic_retry_permitted:false,no_adoptable_adjacency:true};
}
store("p196_eight_eight_ten_row_actual_result",result);
const raw=JSON.stringify(result);store("p196_eight_eight_ten_row_actual_result_text",raw);
const identity=H(raw);store("p196_eight_eight_ten_row_actual_result_identity",identity);
g.status="RETURNED";g.finished_at=new Date().toISOString();g.result_status=result.status;g.result_identity=identity;store(key,g);
return{status:result.status,identity,product_nodes:result.product_nodes,remaining_product_transitions:result.remaining_product_transitions,cuts:result.rejected_transitions,cuts_by_column:result.cuts_by_column,cycle_length:result.analysis?.cycle?.length,rank:!!result.analysis?.rank,reason:result.reason};
}
