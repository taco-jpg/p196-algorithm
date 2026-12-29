"use strict";
// Loads only review-owned checkers. Supplied parser text is never evaluated.
function runReturnedReview(F){
 const loadOwned=name=>{const m={exports:{}};Function("module","exports",F[name])(m,m.exports);return m.exports;};
 const H=loadOwned("hash_runtime.cjs").H,cache=new Map(),memo=t=>{if(!cache.has(t))cache.set(t,H(t));return cache.get(t);};
 const manifest=JSON.parse(F["INPUTS_MANIFEST.json"]),artifacts=JSON.parse(F["ARTIFACTS.json"]);
 const artifact_checks=artifacts.files.map(x=>({name:x.path,pass:typeof F[x.path]==="string"&&["bytes","sha256","git_blob"].every(k=>memo(F[x.path])[k]===x[k])}));
 const I={config:manifest.config,reviewer:manifest.reviewer,execution:manifest.execution,references:manifest.references.map(({local_file,...r})=>r),metadata:JSON.parse(F[manifest.metadata_file]),bodies:Object.fromEntries(manifest.references.map(r=>[r.id,F[r.local_file]]))};
 const metadataPin=memo(F[manifest.metadata_file]);artifact_checks.push({name:"actual_metadata_pin",pass:["bytes","sha256","git_blob"].every(k=>metadataPin[k]===manifest.metadata_pin[k])});
 const source=loadOwned("check_parser_source.cjs").checkParserSource(I,memo);
 const report=loadOwned("check_report_contract.cjs").checkReportContract(JSON.parse(F["PARSER_REVIEW.json"]),I,memo);
 const expectedSource=JSON.parse(F["SOURCE_CHECKS.json"]),expectedReport=JSON.parse(F["REPORT_CONTRACT_CHECKS.json"]);
 const exact=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 artifact_checks.push({name:"returned_source_result_exact",pass:exact(source,expectedSource)});
 artifact_checks.push({name:"returned_report_result_exact",pass:exact(report,expectedReport)});
 return {schema:"p196-serotine134-next2-parser-returned-review-v1",source_checks_passed:source.checks_passed,source_checks_failed:source.checks_failed,report_checks_passed:report.checks_passed,report_checks_failed:report.checks_failed,artifact_checks_passed:artifact_checks.filter(x=>x.pass).length,artifact_checks_failed:artifact_checks.filter(x=>!x.pass).length,artifact_checks,source,report,actual_parser_invocations:0,synthetic_parser_invocations:0,old_suite_runs:0};
}
module.exports={runReturnedReview};
