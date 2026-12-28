"use strict";
module.exports=function runReturned(F){
const loadCjs=text=>{const m={exports:{}};new Function("module",text)(m);return m.exports;},H=loadCjs(F["hash_runtime.cjs"]).H;
const pins=JSON.parse(F["ARTIFACT_PINS.json"]).files,bindings=Object.entries(pins).map(([name,pin])=>({name,pass:JSON.stringify(H(F[name]))===JSON.stringify(pin)}));
if(bindings.some(x=>!x.pass))throw Error("Returned artifact binding failed");
const I=JSON.parse(F["INPUTS.json"]),R=JSON.parse(F["COMBINED_REVIEW.json"]),S=loadCjs(F["check_source.cjs"])(I,H),T=loadCjs(F["check_report.cjs"])(R,I,S,H);
const exactSource=JSON.stringify(S)===JSON.stringify(JSON.parse(F["SOURCE_CHECKS.json"])),exactReport=JSON.stringify(T)===JSON.stringify(JSON.parse(F["REPORT_CHECKS.json"]));
if(S.checks_failed||T.checks_failed||!exactSource||!exactReport)throw Error("Returned current review reproduction mismatch");
return{schema:"p196-native117-six-simpa-returned-reproduction-v1",source_checks:S.checks_passed,report_checks:T.checks_passed,checks_failed:0,source_exact:exactSource,report_exact:exactReport,artifact_bindings:bindings,artifact_checks_passed:bindings.length,originals:0,archives:0,native_processes:0,old_suites:0};
};
