"use strict";
// Review-owned checkers only. Lean source and saved diagnostics remain data.
function runReturnedReview(F){
 const owned=name=>{const m={exports:{}};Function("module","exports",F[name])(m,m.exports);return m.exports;};
 const rawH=owned("hash_runtime.cjs").H,cache=new Map(),H=t=>{if(!cache.has(t))cache.set(t,rawH(t));return cache.get(t);};
 const M=JSON.parse(F["INPUTS_MANIFEST.json"]),A=JSON.parse(F["ARTIFACTS.json"]);
 const artifacts=A.files.map(p=>({name:p.path,pass:typeof F[p.path]==="string"&&["bytes","sha256","git_blob"].every(k=>H(F[p.path])[k]===p[k])}));
 artifacts.push({name:"actual_metadata_pin",pass:["bytes","sha256","git_blob"].every(k=>H(F[M.metadata_file])[k]===M.metadata_pin[k])});
 const I={config:M.config,reviewer:M.reviewer,operations:M.operations,references:M.references.map(({local_file,...r})=>r),metadata:JSON.parse(F[M.metadata_file]),bodies:Object.fromEntries(M.references.map(r=>[r.id,F[r.local_file]]))};
 const source=owned("check_source.cjs").checkSource(I,H),report=owned("check_report_contract.cjs").checkReport(JSON.parse(F["COMBINED_REVIEW.json"]),I,H);
 artifacts.push({name:"exact_source_result",pass:JSON.stringify(source)===JSON.stringify(JSON.parse(F["SOURCE_CHECKS.json"]))});
 artifacts.push({name:"exact_report_result",pass:JSON.stringify(report)===JSON.stringify(JSON.parse(F["REPORT_CONTRACT_CHECKS.json"]))});
 return {schema:"p196-serotine134-nine-seven-twelve-returned-review-v1",source_checks_passed:source.checks_passed,source_checks_failed:source.checks_failed,report_checks_passed:report.checks_passed,report_checks_failed:report.checks_failed,artifact_checks_passed:artifacts.filter(x=>x.pass).length,artifact_checks_failed:artifacts.filter(x=>!x.pass).length,artifact_checks:artifacts,source,report,lean_compilations:0,scalar_enumerations:0,old_suite_runs:0,original_requests:0};
}
module.exports={runReturnedReview};
