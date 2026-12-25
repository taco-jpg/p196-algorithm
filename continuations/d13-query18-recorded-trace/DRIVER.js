function executeQuery18RecordedTraceOnce(){
 const key="query18_joint18_recorded_trace01",g=load(key),cp=load("p196_query18_joint18_trace_consumed_checkpoint_readback");
 if(!g||g.status!=="CONSUMED_BEFORE_BODY"||!g.consumed||g.attempts!==1||g.body_started||g.invocations!==0||!cp?.exact)throw Error("One durable fresh consumed guard required");
 const H=eval("("+load("p196_hash_utf8_function")+")"),src=load("p196_query18_joint18_trace_formatter01_text"),rawInput=load("p196_query18_joint18_first_result_text");
 if(H(src).sha256!=="2b159afd003d3c131c0f16af4d377322a95b2a79813c282b63bdc95b2b1f70fb"||H(src).bytes!==5348||g.formatter.sha256!=="2b159afd003d3c131c0f16af4d377322a95b2a79813c282b63bdc95b2b1f70fb")throw Error("Exact reviewed new trace formatter");
 if(H(rawInput).sha256!=="d0e60634fe4d0b2eb808237b3cc23de811edc3b0413c891811084030adf45821"||H(rawInput).bytes!==113081)throw Error("Exact original Query18 joint18 result");
 g.status="BODY_ENTERED";g.body_started=true;g.invocations=1;g.started_at=new Date().toISOString();store(key,g);
 const start=Date.now();let result;
 try{result=eval("("+src+")")(rawInput,x=>H(x).sha256);}catch(e){const ex={name:String(e?.name||"Error"),message:String(e?.message||e),stack:String(e?.stack||"")};store("p196_query18_joint18_trace_first_exception",ex);result={schema:"p196-query18-joint18-trace-interruption-v1",status:"FAILED_TRANSCRIPTION",reason:ex.message,automatic_retry_permitted:false,lean_verified:false};}
 store("p196_query18_joint18_trace_first_result",result);const raw=JSON.stringify(result);store("p196_query18_joint18_trace_first_result_text",raw);const identity=H(raw);store("p196_query18_joint18_trace_first_result_identity",identity);
 g.status="RETURNED";g.finished_at=new Date().toISOString();g.result_identity=identity;g.result_status=result.status;g.elapsed_ms=Date.now()-start;g.within_result_limit=identity.bytes<=16777216;g.automatic_retry_permitted=false;store(key,g);
 return{status:result.status,identity,counts:result.counts,elapsed_ms:g.elapsed_ms,within_result_limit:g.within_result_limit,lean_verified:false};
}