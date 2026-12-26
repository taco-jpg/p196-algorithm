function executeQuery21W12StencilOnce(){
const key="query21_w12_observed_inlets_stencil01",g=load(key),checkpoint=load("p196_query21_w12_stencil_consumed_checkpoint");
if(!g||g.status!=="CONSUMED_BEFORE_BODY"||g.consumed!==true||g.attempts!==1||g.invocations!==0||g.body_started||!checkpoint?.exact)throw Error("Original consumed intent required");
const H=eval("("+load("p196_hash_utf8_function")+")"),program=load("p196_query21_w12_stencil_program_source01_text"),pin={"blob":"d96e802b82eb31273ae39550a72a4dfab475d63e","sha256":"111af3277af2abe311f8acdbcaf0fbb5198c7f694801c19e20a36e6dbd84e4dd","bytes":5631};
const got=H(program);if(got.sha256!==pin.sha256||got.bytes!==pin.bytes||g.program.sha256!==pin.sha256)throw Error("Exact reviewed source required");
for(const key of ["p196_query21_w12_stencil_result","p196_query21_w12_stencil_result_text","p196_query21_w12_stencil_result_identity","p196_query21_w12_stencil_first_exception"]){if(load(key)!==undefined)throw Error("An original stencil result or exception is already present; no invocation");}
g.status="BODY_ENTERED";g.body_started=true;g.invocations=1;g.started_at=new Date().toISOString();store(key,g);
let result;
try{result=eval("("+program+")")();}catch(e){const exception={name:String(e?.name||"Error"),message:String(e?.message||e),stack:String(e?.stack||"")};store("p196_query21_w12_stencil_first_exception",exception);result={schema:"p196-query21-w12-stencil-interruption.v1",status:"UNKNOWN",reason:exception.message,invocations:1,automatic_retry_permitted:false};}
store("p196_query21_w12_stencil_result",result);
const raw=JSON.stringify(result);store("p196_query21_w12_stencil_result_text",raw);
const identity=H(raw);store("p196_query21_w12_stencil_result_identity",identity);
g.status=identity.bytes<=16777216?"RETURNED":"RETURNED_OVER_LIMIT";g.finished_at=new Date().toISOString();g.result_identity=identity;g.result_status=result.status;g.within_result_limit=identity.bytes<=16777216;g.result_adoptable=g.within_result_limit;store(key,g);
if(!g.within_result_limit)throw Error("First raw result preserved but exceeds the16MiB limit; no adoption or retry");
return{status:result.status,identity,counts:result.counts,cutoff:result.cutoff,resources:result.resources};
}
