function reproduceReview(F){
 const H=Function("return ("+F["hash_factory.js"]+")")()(F["streaming_digests.js"],F["hash_text.js"]);
 const samePin=(t,x)=>{const h=H(t);return h.bytes===x.bytes&&h.sha256===x.sha256&&h.git_blob===x.git_blob;};
 const files=JSON.parse(F["REVIEW_FILE_MANIFEST.json"]);
 for(const row of files.files)if(typeof F[row.path]!=="string"||!samePin(F[row.path],row))throw Error("Review file identity mismatch: "+row.path);
 const M=JSON.parse(F["REVIEW_INPUTS_MANIFEST.json"]);
 const raw=M.parts.map(x=>{if(!samePin(F[x.path],x))throw Error("Review part identity mismatch: "+x.path);return F[x.path];}).join("");
 if(!samePin(raw,M.whole))throw Error("Review complete input identity mismatch");
 const Q=JSON.parse(raw),parse=Function("return ("+F["parse_lean_text.js"]+")")();
 const R=Function("return ("+F["check_source.js"]+")")()(Q,H,parse);
 const expected=JSON.parse(F["INDEPENDENT_CHECKS.json"]);
 if(JSON.stringify(R)!==JSON.stringify(expected))throw Error("Independent complete result differs");
 const report=JSON.parse(F["COMBINED_REVIEW.json"]);
 const C=Function("return ("+F["check_report.js"]+")")()(report,Q,R,H);
 if(JSON.stringify(C)!==JSON.stringify(JSON.parse(F["REPORT_CONTRACT_CHECKS.json"])))throw Error("Report-contract complete result differs");
 const runAuthor=Function("return ("+F["virtual_author_runner.js"]+")")();
 const current=runAuthor(Q.correction.runner,Q.documents);
 if(JSON.stringify(current)!==JSON.stringify(Q.author_runner_reproduction.current))throw Error("Corrected complete author runner differs");
 let originalError=null;try{runAuthor(Q.documents["reproduce.mjs"],Q.documents);}catch(e){originalError=String(e);}
 if(originalError!==Q.author_runner_reproduction.original.error)throw Error("Original author runner failure differs");
 if(R.checks_failed||C.checks_failed||current.exitCode)throw Error("A current static check failed");
 return{schema:"p196-independent-source-review-reproduction-v1",status:"PASS",independent_checks:R.checks_passed,report_contract_checks:C.checks_passed,checks_failed:0,author_checks:JSON.parse(current.stdout).checks_passed,complete_independent_results_equal:true,current_author_runner_equal:true,original_author_failure_equal:true,source_pair:Q.identity.pair,current_author_final:Q.identity.current_final,input_parts:M.parts.length,input_bytes:M.whole.bytes,operations:Q.authority,native_acceptance:false};
}
