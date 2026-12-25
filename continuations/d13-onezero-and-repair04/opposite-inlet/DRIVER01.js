function executeLowSixOneSearchOnce(){
const key="eighteen_word_low_six_one_search01",g=load(key),cp=load("p196_low6one_consumed_checkpoint_readback");
if(!g||g.status!=="CONSUMED_BEFORE_BODY"||!g.consumed||g.attempts!==1||g.body_started||g.invocations!==0||!cp?.exact||!g.result_path_absence_reviewed)throw Error("durable consumed-one intent and absent result required");
const H=eval("("+load("p196_hash_utf8_function")+")"),program=load("p196_low6one_search_source01_text");
if(H(program).sha256!=="2c6ffa665af861371e5926fdb23c9a11d33374723a937533a8b853fe3da29485"||H(program).bytes!==5532||g.program.sha256!==H(program).sha256)throw Error("exact reviewed program required");
g.body_started=true;g.invocations=1;g.status="BODY_ENTERED";g.started_at=new Date().toISOString();store(key,g);
let result;
try{result=eval("("+program+")")();}
catch(e){const exception={name:String(e?.name||"Error"),message:String(e?.message||e),stack:String(e?.stack||"")};store("p196_low6one_first_exception",exception);result={schema:"p196-low6one-driver-interruption-v1",status:"UNKNOWN",exception,invocations:1,automatic_retry_permitted:false};}
store("p196_low6one_first_result",result);
const raw=JSON.stringify(result);store("p196_low6one_first_result_text",raw);
const identity=H(raw);store("p196_low6one_first_result_identity",identity);
g.status="RETURNED";g.finished_at=new Date().toISOString();g.result_status=result.status;g.result_identity=identity;g.raw_result_within_cap=identity.bytes<=16777216;g.adoptable_computational_output=g.raw_result_within_cap&&result.status!=="UNKNOWN";store(key,g);
return{status:result.status,identity,counts:result.counts,resources:result.resources,cutoff:result.cutoff,raw_result_within_cap:g.raw_result_within_cap,lean_verified:false};
}
