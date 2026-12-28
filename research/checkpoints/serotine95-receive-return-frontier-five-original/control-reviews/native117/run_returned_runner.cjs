"use strict";
module.exports=function runReturned(F){
const loadCjs=text=>{const m={exports:{}};new Function("module",text)(m);return m.exports;},H=loadCjs(F["hash_runtime.cjs"]).H;
const pins=JSON.parse(F["ARTIFACT_PINS.json"]).files,bindings=Object.entries(pins).map(([name,pin])=>({name,pass:JSON.stringify(H(F[name]))===JSON.stringify(pin)}));
if(bindings.some(x=>!x.pass))throw Error("Returned artifact binding failed");
const M=JSON.parse(F["INPUTS_MANIFEST.json"]),chunks=M.parts.map((p,i)=>{if(JSON.stringify(H(F[p.name]))!==JSON.stringify(p.pin))throw Error("Input part pin");const x=JSON.parse(F[p.name]);if(x.index!==i+1||x.text.length!==p.characters)throw Error("Input part index");return x.text;}),input=chunks.join("");
if(JSON.stringify(H(input))!==JSON.stringify(M.assembled_input))throw Error("Assembled input pin");
const I=JSON.parse(input),R=JSON.parse(F["CONTROL_REVIEW.json"]),S=loadCjs(F["check_control.cjs"])(I,H),T=loadCjs(F["check_report.cjs"])(R,I,S,H);
const exactSource=JSON.stringify(S)===JSON.stringify(JSON.parse(F["CHECK_RESULTS.json"])),exactReport=JSON.stringify(T)===JSON.stringify(JSON.parse(F["REPORT_CHECKS.json"]));
if(S.checks_failed||T.checks_failed||!exactSource||!exactReport)throw Error("Returned current review reproduction mismatch");
return{schema:"p196-native117-five-receiver-returned-reproduction-v1",source_checks:S.checks_passed,report_checks:T.checks_passed,checks_failed:0,source_exact:exactSource,report_exact:exactReport,artifact_bindings:bindings,artifact_checks_passed:bindings.length,input_parts:chunks.length,assembled_input:H(input),complete_references:Object.keys(I.files).length,originals:0,archives:0,native_processes:0,old_suites:0,parser_invocations:0};
};
