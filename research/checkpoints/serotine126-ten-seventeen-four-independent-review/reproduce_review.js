function reproduceTenSeventeenFourReview(read){
 const makeHash=Function("return ("+read("hash_factory.js")+")")(),H=makeHash(read("streaming_digests.js"),read("hash_text.js"));
 const canon=x=>Array.isArray(x)?"["+x.map(canon).join(",")+"]":x&&typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}":JSON.stringify(x),eq=(a,b)=>canon(a)===canon(b);
 const M=JSON.parse(read("REVIEW_INPUTS_MANIFEST.json"));let text="";
 for(const p of M.parts){const s=read(p.file);if(!eq(H(s),p.pin))throw Error("Input part mismatch: "+p.file);text+=s;}
 if(!eq(H(text),M.complete_pin))throw Error("Complete input mismatch");
 const C=JSON.parse(text),U=Function("return ("+read("source_utilities.js")+")")()();
 const Q=Function("return ("+read("check_source.js")+")")()(C,U,H);
 const R=JSON.parse(read("COMBINED_REVIEW.json")),K=Function("return ("+read("check_contract.js")+")")()(R,C,U,H);
 if(!eq(Q,JSON.parse(read("SOURCE_CHECKS.json"))))throw Error("Source result mismatch");
 if(!eq(K,JSON.parse(read("REPORT_CONTRACT_CHECKS.json"))))throw Error("Contract result mismatch");
 if(Q.checks_failed||K.checks_failed)throw Error("Review failure");
 return{schema:"p196-r126-ten-seventeen-four-returned-review-reproduction-v1",source_checks:Q.checks_passed,contract_checks:K.checks_passed,checks_failed:0,full_input_pin:M.complete_pin,input_parts:M.parts.length,exact_saved_results:true,source_and_audit_changed:false,native_execution:false,scalar_census:false,original_acquisition:false};
}
