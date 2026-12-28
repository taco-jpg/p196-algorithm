export async function reproduce(readText){
 const names=["INPUTS.json","check_source.cjs","check_report.cjs","hash_runtime.cjs","CHECKS.json","REPORT_CHECKS.json",
 "TenFourSevenNineReturnFrontier/COMBINED_REVIEW.json","TenFourSixFifteenReturnFrontier/COMBINED_REVIEW.json","TenFourSixFiveSevenNongrowingFrontier/COMBINED_REVIEW.json"];
 const files=Object.fromEntries(await Promise.all(names.map(async p=>[p,await readText(p)])));
 const h={exports:{}},s={exports:{}},r={exports:{}};
 new Function("module",files["hash_runtime.cjs"])(h);
 new Function("module",files["check_source.cjs"])(s);
 new Function("module",files["check_report.cjs"])(r);
 const input=JSON.parse(files["INPUTS.json"]);
 const reports={Task44:JSON.parse(files[names[6]]),Task52:JSON.parse(files[names[7]]),low00:JSON.parse(files[names[8]])};
 const source=s.exports.run(input,h.exports.H),contract=r.exports.run(reports,input,source);
 if(JSON.stringify(source)!==files["CHECKS.json"].trim()&&JSON.stringify(source)!==JSON.stringify(JSON.parse(files["CHECKS.json"])))throw Error("Saved current checks differ");
 if(JSON.stringify(contract)!==JSON.stringify(JSON.parse(files["REPORT_CHECKS.json"])))throw Error("Saved report checks differ");
 if(source.checks_failed||contract.checks_failed)throw Error("Current independent checks failed");
 return {status:"PASS",current_source_checks:source.checks_passed,strict_report_contract_checks:contract.checks_passed,failed:0,successor_reports:3,complete_references:input.references.length,complete_reference_bytes:input.references.reduce((n,x)=>n+x.hash.bytes,0),native_execution:false,old_scalar_suite_executed:false,author_checker_executed:false};
}
