(function reproduceUpperTailSourceCollector(T,inputsText,generatorText,verifierText,expectedChecksText,G){
 const I=JSON.parse(inputsText),C=JSON.parse(T.config);
 const controls=eval(generatorText)(T.baseline_publisher,T.baseline_workflow,C,G);
 if(controls.publisher!==T.publisher||controls.workflow!==T.workflow||JSON.stringify(controls.derivation,null,2)+"\n"!==T.derivation)throw Error("Complete executable derivation mismatch");
 const result=eval(verifierText)(T,I,G),actual=JSON.stringify(result,null,2)+"\n";
 if(actual!==expectedChecksText||result.status!=="PASS"||result.checks.some(x=>!x.pass))throw Error("Author static reproduction mismatch");
 return{schema:"p196.e8.upper-tail-ten-source01-first-collector-reproduction.v1",status:"PASS_EXACT_DERIVATION_AND_STATIC_REPRODUCTION",publisher:G.textPin(controls.publisher),workflow:G.textPin(controls.workflow),derivation:G.textPin(T.derivation),checks:G.textPin(actual),check_count:result.check_count,compiler_calls:0,original_requests:0,original_log_requests:0,opaque_body_reads:0,LOCAL_remote_reads:0,runtime_calls:0,ref_writes:0};
})
