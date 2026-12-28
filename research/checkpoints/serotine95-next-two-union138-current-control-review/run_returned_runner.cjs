"use strict";
module.exports=function(files,referenceContents){
const load=name=>{const m={exports:{}};new Function("module","exports",files[name])(m,m.exports);return m.exports;};
const manifest=JSON.parse(files["INPUT_REFERENCES.json"]),git=JSON.parse(files["GIT_SOURCE_EVIDENCE.json"]),physical=JSON.parse(files["PHYSICAL_SOURCE_EVIDENCE.json"]),{H}=load("hash_runtime.cjs");
const refs=Object.fromEntries(manifest.references.map(r=>[r.key,{...r,content:referenceContents[r.key]}]));
const I={prefix:manifest.source_prefix,refs,git},a=load("check_current.cjs")(I,H),b=load("check_physical.cjs")(I,physical),c=load("check_report.cjs")(I,a,b,JSON.parse(files["CONTROL_REVIEW.json"]));
for(const [result,name] of [[a,"CONTROL_CHECKS.json"],[b,"PHYSICAL_CHECKS.json"],[c,"REPORT_CHECKS.json"]])if(JSON.stringify(result)!==JSON.stringify(JSON.parse(files[name])))throw Error("Complete returned result differs: "+name);
return{source_checks:a.checks_passed,physical_checks:b.checks_passed,report_checks:c.checks_passed,checks_passed:a.checks_passed+b.checks_passed+c.checks_passed,checks_failed:a.checks_failed+b.checks_failed+c.checks_failed,references:manifest.references.length,reference_bytes:manifest.references.reduce((n,r)=>n+r.pin.bytes,0),all_results_exact:true,native_executed:false};
};