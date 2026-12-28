"use strict";
module.exports=function runReturned(files){
 const hm={exports:{}};new Function("module",files["hash_runtime.cjs"])(hm);const H=hm.exports.H;
 const pins=JSON.parse(files["REPRODUCTION_FILES.json"]);let artifact_bindings=0;
 for(const[n,p]of Object.entries(pins)){if(JSON.stringify(H(files[n]))!==JSON.stringify(p))throw Error("Returned artifact pin "+n);artifact_bindings++;}
 const cm={exports:{}},rm={exports:{}};new Function("module",files["check_source.cjs"])(cm);new Function("module",files["check_report.cjs"])(rm);
 const I=JSON.parse(files["INPUTS.json"]),R=JSON.parse(files["COMBINED_REVIEW.json"]),S=cm.exports(I,H),T=rm.exports(R,I,S,H);
 if(JSON.stringify(S)!==JSON.stringify(JSON.parse(files["CHECKS.json"]))||S.checks_failed)throw Error("Source result mismatch");
 if(JSON.stringify(T)!==JSON.stringify(JSON.parse(files["REPORT_CHECKS.json"]))||T.checks_failed)throw Error("Report result mismatch");
 return{status:"CURRENT_SOURCE_AND_REPORT_REPRODUCED",source_checks_passed:S.checks_passed,report_checks_passed:T.checks_passed,checks_passed:S.checks_passed+T.checks_passed,checks_failed:0,artifact_bindings,complete_references:Object.keys(I.files).length,method:"Entire returned current CJS source and report verifiers in V8; candidate Lean is data only",host_mjs_executed:false,candidate_executions:0,native_executions:0,scalar_censuses:0,historical_suites:0,original_requests:0,parser_invocations:0,archive_requests:0,opaque_body_reads:0};
};