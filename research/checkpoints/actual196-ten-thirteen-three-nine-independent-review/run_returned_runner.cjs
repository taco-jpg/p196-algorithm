"use strict";
const {H}=require("./hash_runtime.cjs");
const sourceChecker=require("./check_review.cjs");
const reportChecker=require("./check_report.cjs");
function run(read){
  const manifest=JSON.parse(read("INPUTS_MANIFEST.json")),references=[];
  for(const p of manifest.parts){
    const raw=read(p.path),pin=H(raw);
    if(!["bytes","sha256","git_blob"].every(k=>pin[k]===p[k]))throw new Error("Input part pin: "+p.path);
    const body=JSON.parse(raw);
    if(body.index!==p.index||JSON.stringify(body.references.map(r=>r.alias))!==JSON.stringify(p.aliases))throw new Error("Part roles: "+p.path);
    references.push(...body.references);
  }
  const input={...manifest.input_header,references};
  if(JSON.stringify(references.map(({text,...r})=>r))!==JSON.stringify(manifest.references))throw new Error("Exact complete reference manifest");
  const source=sourceChecker.run(input,H),report=JSON.parse(read("COMBINED_REVIEW.json"));
  const contract=reportChecker.run(report,source,input,H);
  if(JSON.stringify(source)!==JSON.stringify(JSON.parse(read("CHECK_RESULTS.json"))))throw new Error("Returned source result changed");
  if(JSON.stringify(contract)!==JSON.stringify(JSON.parse(read("REPORT_CHECKS.json"))))throw new Error("Returned report result changed");
  if(source.checks_failed||contract.checks_failed)throw new Error("Current review failure");
  return {schema:"p196-ten-thirteen-three-nine-returned-review-v1",status:"PASS",source_checks:source.checks_passed,report_checks:contract.checks_passed,total_checks:source.checks_passed+contract.checks_passed,checks_failed:0,input_parts:manifest.parts.length,reference_count:references.length,reference_bytes:input.reference_bytes,source,contract,original_requests:0,scalar_diagnostics_executed:0,native_processes:0};
}
module.exports={run};
