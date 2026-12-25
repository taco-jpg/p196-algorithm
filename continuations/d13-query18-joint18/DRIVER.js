function executeQuery18JointStencilOnce(){
 const key="query18_joint18_stencil_search01",g=load(key),cp=load("p196_query18_joint18_consumed_checkpoint_readback");
 if(!g||g.status!=="CONSUMED_BEFORE_BODY"||!g.consumed||g.attempts!==1||g.body_started||g.invocations!==0||!cp?.exact)throw Error("One durable fresh consumed guard required");
 const H=eval("("+load("p196_hash_utf8_function")+")"),src=load("p196_query18_joint18_program_text"),rawInput=load("p196_four_six_eighteen_actual_result_text");
 if(H(src).sha256!=="2a9188cabd866b957d506da1343be5b9dae7bd0404d65d8c75287d50820f8dcc"||H(src).bytes!==6903||g.program.sha256!=="2a9188cabd866b957d506da1343be5b9dae7bd0404d65d8c75287d50820f8dcc")throw Error("Exact reviewed new program");
 if(H(rawInput).sha256!=="e406c69f2d22b0d1c715dd5458197b2730f7ca9b56dd0e9081f3e4c3ac1e9238"||H(rawInput).bytes!==1443794)throw Error("Exact original Query18 result");
 g.status="BODY_ENTERED";g.body_started=true;g.invocations=1;g.started_at=new Date().toISOString();store(key,g);
 const start=Date.now();let result;
 try{result=eval("("+src+")")();}catch(e){const ex={name:String(e?.name||"Error"),message:String(e?.message||e),stack:String(e?.stack||"")};store("p196_query18_joint18_first_exception",ex);result={schema:"p196-query18-joint18-interruption-v1",status:"UNKNOWN",reason:ex.message,automatic_retry_permitted:false,lean_verified:false};}
 store("p196_query18_joint18_first_result",result);const raw=JSON.stringify(result);store("p196_query18_joint18_first_result_text",raw);const identity=H(raw);store("p196_query18_joint18_first_result_identity",identity);
 g.status="RETURNED";g.finished_at=new Date().toISOString();g.result_identity=identity;g.result_status=result.status;g.elapsed_ms=Date.now()-start;g.within_result_limit=identity.bytes<=16777216;g.automatic_retry_permitted=false;store(key,g);
 return{status:result.status,identity,counts:result.counts,cutoff:result.cutoff,elapsed_ms:g.elapsed_ms,within_result_limit:g.within_result_limit,lean_verified:false};
}
