async function reproduceJointReview(read) {
 const [indexText,digestCode,hashCode,helperCode,checkCode,contractCode,expectedText,contractText]=await Promise.all(["REVIEW_INPUTS_MANIFEST.json","streaming_digests.js","hash_text.js","source_review_helpers.js","check_source_api.js","check_report_contracts.js","CHECKS.json","REPORT_CONTRACT_CHECKS.json"].map(read));
 const D=new Function(digestCode+"\nreturn makeStreamingDigests;")()();
 const H=new Function("D",hashCode+"\nreturn hashText;")(D);
 const index=JSON.parse(indexText),equalPin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 const parts=await Promise.all(index.parts.map(async p=>{const body=await read(p.path);if(!equalPin(H(body),p))throw Error("Input part mismatch "+p.path);return body;}));
 const all=parts.join("");if(!equalPin(H(all),index.whole))throw Error("Complete input mismatch");
 const I=JSON.parse(all),L=new Function(helperCode+"\nreturn makeSourceReviewHelpers;")()();
 const result=new Function(checkCode+"\nreturn reviewJointSources;")()(I,H,L);
 if(JSON.stringify(result)!==JSON.stringify(JSON.parse(expectedText)))throw Error("Source/API check result differs from saved complete result");
 if(result.unique_checks_failed)throw Error("Source/API static failure");
 const reports={consumer:JSON.parse(await read(index.reports.consumer)),provider:JSON.parse(await read(index.reports.provider))};
 const contracts=new Function(contractCode+"\nreturn checkReviewContracts;")()(I,result,reports,H,L);
 if(JSON.stringify(contracts)!==JSON.stringify(JSON.parse(contractText)))throw Error("Report-contract result differs");
 for(const role of ["consumer","provider"]){if(contracts[role].checks_failed||reports[role].report_contract_checks.checks_passed!==contracts[role].checks_passed||reports[role].report_contract_checks.checks_failed!==0)throw Error("Report-contract count mismatch");}
 return{schema:"p196-joint-1912-history-width-five-returned-reproduction-v1",status:"SOURCE_API_PASS_NATIVE_PENDING",consumer:{source_checks:result.consumer.checks_passed,contract_checks:contracts.consumer.checks_passed,failed:0},provider:{source_checks:result.provider.checks_passed,contract_checks:contracts.provider.checks_passed,failed:0},unique_source_checks:result.unique_checks,shared_source_checks:result.shared_checks,complete_input:H(all),complete_input_file_versions:64,source_origins:{consumer:I.configuration.consumer.origin,provider:I.configuration.provider.origin},operations:I.operation_limits};
}
