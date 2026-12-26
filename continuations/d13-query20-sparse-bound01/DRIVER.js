function executeSeventeenSixteenSparseOnce(){
const PROGRAM_BINDING={"blob":"57e60d8c3aca4be95a844005b335063223b470c5","sha256":"84ff897dda1e2bb6ccc6afc35802062467212ef026b168c8c119096e3c3fc131","bytes":74990,"path":"continuations/d13-query20-sparse-bound01/PROGRAM.js","role":"Exact reviewed Query20 algorithm with five actually accepted source descriptors"};
const ACCEPTANCE_BINDING={"blob":"0adfe75331e7297b3e587f4b40b50669b9dc3768","sha256":"2ca8abc81215fbdf3fd2bbd04898cacfcd92886129ff6ece29e22d1cd38b3182","bytes":32557,"path":"continuations/d13-query20-sparse-bound01/ACTUAL_ACCEPTANCE.json","role":"Exact original five-source forty-five-audit acceptance bundle","status":"ACTUAL_ACCEPTED_SOURCE_OBJECT_RECEIPTS_REVIEWED"};
if(!PROGRAM_BINDING||!ACCEPTANCE_BINDING)throw Error("query20 source-only preparation is unbound; actual five-source receipts and independent final binding review are required");
const key="history159_seventeen_sixteen_sparse_query20_execution01";
const g=load(key),checkpoint=load("p196_query20_sparse17_consumed_checkpoint_readback");
if(!g||g.status!=="CONSUMED_BEFORE_BODY"||g.consumed!==true||g.attempts!==1||g.body_started||g.invocations!==0||!checkpoint?.exact)throw Error("durable consumed-one guard required");
const H=eval("("+load("p196_hash_utf8_function")+")");
const program=load("p196_query20_sparse17_query_bound_text");
if(H(program).sha256!==PROGRAM_BINDING.sha256||H(program).bytes!==PROGRAM_BINDING.bytes)throw Error("exact reviewed query20 program");
if(g.program_sha256!==PROGRAM_BINDING.sha256)throw Error("consumed intent must bind exact program");
const rawBundle=load("p196_query20_sparse17_actual_bundle_text");
if(!g.acceptance_bundle||ACCEPTANCE_BINDING.status!=="ACTUAL_ACCEPTED_SOURCE_OBJECT_RECEIPTS_REVIEWED"||g.acceptance_bundle.sha256!==ACCEPTANCE_BINDING.sha256||g.acceptance_bundle.bytes!==ACCEPTANCE_BINDING.bytes||H(rawBundle).sha256!==ACCEPTANCE_BINDING.sha256||H(rawBundle).bytes!==ACCEPTANCE_BINDING.bytes||g.acceptance_bundle.status!=="ACTUAL_ACCEPTED_SOURCE_OBJECT_RECEIPTS_REVIEWED")throw Error("exact actual acceptance bundle");
g.body_started=true;g.invocations=1;g.status="BODY_ENTERED";g.started_at=new Date().toISOString();store(key,g);
let result;
try{
 const mod=eval(program+"\nsavedNineteenthSeventeenSixteenSparseModule()");
 result=mod.refine([
  load("p196_zero_filter_base_input_text"),load("p196_zero_filter_six_input_text"),
  load("p196_binary04_actual_result_text"),load("p196_zero_actual_result_text"),
  load("p196_eighth_actual_result_text"),load("p196_ninth_actual_result_text"),
  load("p196_tenth_actual_result_text"),load("p196_linked_six_actual_result_text"),
  load("p196_two_eight_actual_result_text"),load("p196_ten_row_gap_actual_result_text"),
  load("p196_seventeen_ten_row_actual_result_text"),
  load("p196_eight_eight_ten_row_actual_result_text"),
  load("p196_seventeen_twelve_low_one_actual_result_text"),
  load("p196_seventeen_sixteen_fourteen_twelve_actual_result_text"),
  load("p196_four_six_eighteen_actual_result_text"),
  load("p196_thirteen_six_eighteen_actual_result_text")
 ],JSON.parse(rawBundle));
}catch(e){
 const exception={name:String(e&&e.name||"Error"),message:String(e&&e.message||e),stack:String(e&&e.stack||"")};
 store("p196_query20_sparse17_first_exception",exception);
 result={schema:"p196-seventeen-sixteen-sparse-query20-driver-interruption-v1",status:"UNKNOWN",reason:exception.message,invocations:1,automatic_retry_permitted:false,no_adoptable_adjacency:true};
}
store("p196_query20_sparse17_actual_result",result);
const raw=JSON.stringify(result);store("p196_query20_sparse17_actual_result_text",raw);
const identity=H(raw);store("p196_query20_sparse17_actual_result_identity",identity);
g.status="RETURNED";g.finished_at=new Date().toISOString();g.result_status=result.status;g.result_identity=identity;store(key,g);
return{status:result.status,identity,product_nodes:result.product_nodes,remaining_product_transitions:result.remaining_product_transitions,cuts:result.rejected_transitions,cuts_by_column:result.cuts_by_column,cycle_length:result.analysis?.cycle?.length,rank:!!result.analysis?.rank,reason:result.reason};
}
