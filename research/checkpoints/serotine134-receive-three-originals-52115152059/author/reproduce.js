function reproduceThreeReceiver(F){
 const H=Function(F["author/hash_factory.js"]+";return makeHash;")()(F["author/streaming_digests.js"],F["author/hash_text.js"]);
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=(body,expected)=>{const got=H(body);if(!equal(got,{bytes:expected.bytes,sha256:expected.sha256,git_blob:expected.git_blob}))throw Error("Complete returned text pin mismatch");};
 const M=JSON.parse(F["author/INPUTS_MANIFEST.json"]);
 const joined=M.parts.map(p=>{if(typeof F[p.path]!=="string")throw Error("Missing complete input part");pin(F[p.path],p);return F[p.path];}).join("");
 pin(joined,M.joined);
 const I=JSON.parse(joined);
 if(!equal(I.current_contract,JSON.parse(F["REVIEW_CONTRACT.json"])))throw Error("Current contract differs from returned input");
 const original=Function(F["author/check_original_source.js"]+";return checkReceiverPacket;")();
 const current=Function(F["author/check_current_source.js"]+";return checkCurrentReceiverPacket;")();
 const result=current(I,H,original);
 if(JSON.stringify(result,null,2)+"\n"!==F["author/AUTHOR_CHECKS.json"])throw Error("Returned result differs");
 if(JSON.stringify(result.inherited_implementation.result,null,2)+"\n"!==F["author/ORIGINAL_AUTHOR_CHECKS.json"])throw Error("Original result differs");
 if(result.status!=="PASS"||result.current_revision_checks_failed!==0||result.inherited_implementation.checks_failed!==0)throw Error("Static checks failed");
 return {status:"PASS",source_commit:I.revision.source_commit,current_revision_checks:result.current_revision_checks_passed,inherited_implementation_checks:result.inherited_implementation.checks_passed,inherited_models:result.inherited_implementation.model_count,returned_result_exact:true,python_or_native_executed:false,original_requests:0};
}
