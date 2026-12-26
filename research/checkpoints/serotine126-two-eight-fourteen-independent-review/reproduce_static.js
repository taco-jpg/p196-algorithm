function reproduceReview(read){
 const U=Function("return "+read("evidence_utils.js"))();
 const H=Function("U",read("hash_text.js")+";return hashText;")(U);
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const manifest=JSON.parse(read("REVIEW_INPUTS_MANIFEST.json"));
 const inputParts=manifest.parts.map(p=>{const s=read(p.path);if(!eq(H(s),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}))throw Error("Input part mismatch "+p.path);return s;});
 const serial=inputParts.join("");if(!eq(H(serial),manifest.whole))throw Error("Whole input mismatch");
 const I=JSON.parse(serial);
 const check=Function(read("check_source.js")+";return checkTwoEightFourteen;")();
 const R=check(I,H);if(R.checks_failed||!eq(R,JSON.parse(read("SOURCE_CHECKS.json"))))throw Error("Independent source-check reproduction mismatch");
 const F=JSON.parse(read("MATHEMATICAL_FINDINGS.json")),D=JSON.parse(read("INDEPENDENCE_AND_PROVENANCE.json"));
 const build=Function(read("build_report.js")+";return buildTwoEightReview;")();
 const C=build(I,R,F,D,H);if(!eq(C,JSON.parse(read("COMBINED_REVIEW.json"))))throw Error("Report reproduction mismatch");
 const verify=Function(read("check_report_contract.js")+";return checkTwoEightReport;")();
 const K=verify(C,I,R,H);if(K.checks_failed||!eq(K,JSON.parse(read("REPORT_CONTRACT_CHECKS.json"))))throw Error("Report-contract reproduction mismatch");
 return {source_checks:R.checks_passed,report_contract_checks:K.checks_passed,failed:0,report_pin:H(read("COMBINED_REVIEW.json")),whole_input:manifest.whole,parts:manifest.parts.length,scope:"Static UTF-8 reproduction only; no Lean, scalar diagnostic, original, binary, native, intake or ref operation."};
}
