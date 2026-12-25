function executeColumnLowSixZeroSearchOnce(){
const key="query18_column_low6_zero_search01",g=load(key),cp=load("p196_column_low6_zero_consumed_checkpoint_readback");
if(!g||g.status!=="CONSUMED_BEFORE_BODY"||!g.consumed||g.attempts!==1||g.body_started||g.invocations!==0||!cp?.exact||!g.result_path_absence_reviewed)throw Error("durable consumed-one intent and absent result required");
const H=eval("("+load("p196_hash_utf8_function")+")"),program=load("p196_column_low6_zero_search_source01_text");
if(H(program).sha256!=="b0b5b672f3db9a5096809a4d1e5e706a6590ed695b0dce1c4d92a69b5fda75e4"||H(program).bytes!==5565||g.program.sha256!==H(program).sha256)throw Error("exact reviewed program required");
g.body_started=true;g.invocations=1;g.status="BODY_ENTERED";g.started_at=new Date().toISOString();store(key,g);
let result;
try{result=eval("("+program+")")();}
catch(e){const exception={name:String(e?.name||"Error"),message:String(e?.message||e),stack:String(e?.stack||"")};store("p196_column_low6_zero_first_exception",exception);result={schema:"p196-column-low6-zero-driver-interruption-v1",status:"UNKNOWN",exception,invocations:1,automatic_retry_permitted:false};}
store("p196_column_low6_zero_first_result",result);
const raw=JSON.stringify(result);store("p196_column_low6_zero_first_result_text",raw);
const identity=H(raw);store("p196_column_low6_zero_first_result_identity",identity);
g.status="RETURNED";g.finished_at=new Date().toISOString();g.result_status=result.status;g.result_identity=identity;g.raw_result_within_cap=identity.bytes<=16777216;g.adoptable_computational_output=g.raw_result_within_cap&&result.status!=="UNKNOWN";store(key,g);
return{status:result.status,identity,counts:result.counts,resources:result.resources,cutoff:result.cutoff,raw_result_within_cap:g.raw_result_within_cap,lean_verified:false};
}
