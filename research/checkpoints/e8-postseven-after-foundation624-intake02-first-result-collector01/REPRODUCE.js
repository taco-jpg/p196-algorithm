function ReproducePostSevenLargeCollector(inputTexts,verifierText,expectedChecksText,G){
 const result=eval("("+verifierText+")")(inputTexts,G);
 const text=JSON.stringify(result,null,2)+"\n";
 if(text!==expectedChecksText)throw Error("Exact static evidence reproduction mismatch");
 return{schema:"p196.e8.postseven-foundation625-first-large-collector-static-reproduction.v1",status:"PASS_EXACT_REPRODUCTION",checks:G.textPin(text),passed:result.passed,failed:result.failed,compiler_calls:0,intake_calls:0,original_requests:0,ref_writes:0};
}
