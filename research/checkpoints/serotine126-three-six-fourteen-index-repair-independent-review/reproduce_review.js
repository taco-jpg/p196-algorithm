function reproduceThreeSixFourteenRepairReview(read){
 const H=Function("return ("+read("hash_factory.js")+")")()(read("streaming_digests.js"),read("hash_text.js"));
 const canon=x=>Array.isArray(x)?"["+x.map(canon).join(",")+"]":x&&typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}":JSON.stringify(x),eq=(a,b)=>canon(a)===canon(b);
 const I=JSON.parse(read("REVIEW_INPUTS_MANIFEST.json"));let body="";
 for(const p of I.parts){const s=read(p.file);if(!eq(H(s),p.pin))throw Error("Input part mismatch "+p.file);body+=s;}
 if(!eq(H(body),I.complete_pin))throw Error("Full input mismatch");
 const C=JSON.parse(body),U=Function("return ("+read("source_utilities.js")+")")()();
 const Q=Function("return ("+read("check_source.js")+")")()(C,U,H),R=JSON.parse(read("COMBINED_REVIEW.json"));
 const K=Function("return ("+read("check_contract.js")+")")()(R,C,U,H);
 if(!eq(Q,JSON.parse(read("SOURCE_CHECKS.json")))||!eq(K,JSON.parse(read("REPORT_CONTRACT_CHECKS.json"))))throw Error("Saved result mismatch");
 if(Q.checks_failed||K.checks_failed)throw Error("Review failed");
 return{source_checks:Q.checks_passed,contract_checks:K.checks_passed,checks_failed:0,author_reproduced_checks:Q.author_reproduction.passed,input_parts:I.parts.length,full_input_pin:I.complete_pin,exact_saved_results:true,native_execution:false,scalar_census:false,original_acquisition:false};
}
