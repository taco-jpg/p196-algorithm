"use strict";
const INPUT_PIN = {"bytes":492309,"sha256":"c919137be4130db6f152c145db8a97047a3c2f63c59776a791cf0bc666e4f5b1","git_blob":"9299fc0a6316fcddd35ef85dbbea89a2c85d0aff"};
function reproduceReturned(files){
 const moduleFrom=name=>{const m={exports:{}};new Function("module",files[name])(m);return m.exports;};
 const {H}=moduleFrom("hash_runtime.cjs"),canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}",eq=(a,b)=>canon(a)===canon(b);
 if(!eq(H(files["INPUTS.json"]),INPUT_PIN))throw Error("Complete fixed review input pin");
 const input=JSON.parse(files["INPUTS.json"]),source=moduleFrom("check_source.cjs").checkSource(input,H),report=JSON.parse(files["COMBINED_REVIEW.json"]),contract=moduleFrom("check_report.cjs").checkReport(report,input,H,source,files["check_source.cjs"]);
 if(!eq(source,JSON.parse(files["CHECKS.json"])))throw Error("Whole source result serialization");
 if(!eq(contract,JSON.parse(files["REPORT_CHECKS.json"])))throw Error("Whole report result serialization");
 if(source.checks_failed||contract.checks_failed)throw Error("Current review failed");
 return{schema:"p196-native117-returned-width-selection-review-v1",status:"PASS",source_checks_passed:source.checks_passed,report_checks_passed:contract.checks_passed,artifact_binding_checks_passed:3,checks_failed:0,reference_count:input.references.length,reference_bytes:input.references.reduce((n,r)=>n+r.bytes,0),source_checker_pin:H(files["check_source.cjs"]),report_checker_pin:H(files["check_report.cjs"]),input_pin:INPUT_PIN,operations:{scalar_enumerations:0,old_scalar_suite_replays:0,author_checker_executions:0,native_processes:0,original_requests:0,parser_invocations:0,archive_requests:0,opaque_body_reads:0,ref_mutations:0}};
}
module.exports={reproduceReturned};
