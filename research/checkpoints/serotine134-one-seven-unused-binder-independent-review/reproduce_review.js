function reproduceReview(files){
 const D=Function(files["utilities/streaming_digests.js"]+";return makeStreamingDigests();")();
 const H=Function("D",files["utilities/hash_text.js"]+";return hashText;")(D);
 const P=Function(files["utilities/lean_parser.js"]+";return {declarations,explicitArguments,auditExamples};")();
 const input=JSON.parse(files["REVIEW_INPUTS.json"]),check=Function(files["review_repair.js"]+";return checkRepair;")();
 const actual=check(input,H,P),expected=JSON.parse(files["STATIC_CHECKS.json"]);
 const report=JSON.parse(files["COMBINED_REVIEW.json"]),contract=Function(files["review_contract.js"]+";return checkReport;")()(report);
 return{schema:"p196-independent-review-reproduction-v1",static_result_exact:JSON.stringify(actual)===JSON.stringify(expected),contract_result_exact:JSON.stringify(contract)===JSON.stringify(report.report_contract_checks),checks_passed:actual.checks_passed,checks_failed:actual.checks_failed,contract_passed:contract.passed,contract_failed:contract.failed,native_actions:0,scalar_censuses:0,intake_invocations:0};
}