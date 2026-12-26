function reproduceRepairReview(readText) {
 const I=JSON.parse(readText("REVIEW_INPUTS.json"));
 const D=Function(readText("DIGESTS.js")+";return makeStreamingDigests();")();
 const H=Function("D",readText("HASH_TEXT.js")+";return hashText;")(D);
 const P=Function(readText("LEAN_TEXT.js")+";return {declarations,explicitArguments,auditExamples};")();
 const run=Function(readText("verify_repair.js")+";return verifyRepair;")()(I,H,P);
 const report=JSON.parse(readText("COMBINED_REVIEW.json"));
 const contract=Function(readText("verify_report_contract.js")+";return verifySourceReport;")()(report,I,H,P);
 if(JSON.stringify(run)!==JSON.stringify(JSON.parse(readText("CHECK_RESULTS.json")))) throw Error("Static result differs");
 if(JSON.stringify(contract)!==JSON.stringify(JSON.parse(readText("CONTRACT_CHECK.json")))) throw Error("Report contract differs");
 return {static_checks:run.checks_passed,static_failures:run.checks_failed,contract_checks:contract.checks_passed,contract_failures:contract.checks_failed,native_invocations:0,scalar_census_invocations:0};
}
if(typeof module!=="undefined") module.exports={reproduceRepairReview};
if(typeof require!=="undefined"&&typeof module!=="undefined"&&require.main===module){
 const fs=require("fs"),path=require("path");
 console.log(JSON.stringify(reproduceRepairReview(n=>fs.readFileSync(path.join(__dirname,n),"utf8")),null,2));
}
