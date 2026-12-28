"use strict";
module.exports=function(files){
const load=(name)=>{const m={exports:{}};new Function("module","exports",files[name])(m,m.exports);return m.exports;};
const {H}=load("hash_runtime.cjs"),M=JSON.parse(files["INPUTS_MANIFEST.json"]),eq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
let text="";for(const p of M.parts){if(!eq(H(files[p.file]),p))throw Error("part mismatch "+p.file);text+=files[p.file];}
if(!eq(H(text),M.assembled_input))throw Error("assembled input mismatch");
const I=JSON.parse(text),R=load("check_source.cjs")(I,H),P=load("check_report.cjs")(I,R,JSON.parse(files["COMBINED_REVIEW.json"]),H);
if(JSON.stringify(R)!==JSON.stringify(JSON.parse(files["SOURCE_CHECKS.json"])))throw Error("source checks differ");
if(JSON.stringify(P)!==JSON.stringify(JSON.parse(files["REPORT_CHECKS.json"])))throw Error("report checks differ");
return{source_checks:R.checks_passed,report_checks:P.checks_passed,checks_passed:R.checks_passed+P.checks_passed,checks_failed:R.checks_failed+P.checks_failed,parts:M.parts.length,whole_input:H(text),source_and_report_exact:true,native_executed:false};
};
