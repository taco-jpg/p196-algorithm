function executeOriginalSavedSixFormatterOnce(){
const key="history159_saved_six_successor_format01",g=load(key),rb=load("p196_base6_format_consumed_checkpoint_readback");
if(!g||g.status!=="CONSUMED_BEFORE_BODY"||g.consumed!==true||g.attempts!==1||g.body_started||g.invocations!==0||!rb?.exact)throw Error("durable consumed-one formatter intent required");
const H=eval("("+load("p196_hash_utf8_function")+")"),program=load("p196_base6_formatter_program01_text");
if(H(program).sha256!=="bce1f24f69a15438fcddf3c456cae6a8e520f3c603a9b40ba1b568943572e593"||H(program).bytes!==10361||g.program_sha256!=="bce1f24f69a15438fcddf3c456cae6a8e520f3c603a9b40ba1b568943572e593")throw Error("Exact reviewed formatter program required");
g.body_started=true;g.invocations=1;g.status="BODY_ENTERED";g.started_at=new Date().toISOString();store(key,g);
let result;
try{result=eval("("+program+")")(load("p196_original_saved_six_text"),load("p196_base6_D_source_text"),load("p196_base6_coverage_source01_text"),load("p196_base6_negative_source01_text"),H);}
catch(e){const exception={name:String(e?.name||"Error"),message:String(e?.message||e),stack:String(e?.stack||"")};store("p196_base6_formatter_first_exception",exception);result={schema:"p196-original-saved-six-formatter-interruption-v1",status:"INCOMPLETE",reason:exception.message,invocations:1,no_adoptable_source_package:true,automatic_retry_permitted:false};}
store("p196_base6_formatter_first_result",result);
const raw=JSON.stringify(result);store("p196_base6_formatter_first_result_text",raw);
const identity=H(raw);store("p196_base6_formatter_first_result_identity",identity);
g.status="RETURNED";g.finished_at=new Date().toISOString();g.result_status=result.status;g.result_identity=identity;store(key,g);
return{status:result.status,identity,counts:result.counts,reason:result.reason};
}
