"use strict";
const {H}=require("./hash_runtime.cjs");
const {checkSource,stable}=require("./check_source.cjs");
const {checkReport}=require("./check_report.cjs");
function runReturned(readText) {
  if(typeof readText!=="function")throw Error("A read-only ordinary-file adapter is required");
  const artifacts=JSON.parse(readText("REPRODUCTION_FILES.json")),artifactChecks=[];
  const add=(id,ok)=>artifactChecks.push({id,ok:!!ok});
  const cache={};
  for(const f of artifacts.files) {
    const body=readText(f.name);cache[f.name]=body;
    add("whole-returned-artifact:"+f.name,stable(H(body))===stable({bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob}));
  }
  if(artifactChecks.some(c=>!c.ok))throw Error("Returned artifact mismatch");
  const manifest=JSON.parse(cache["INPUTS_MANIFEST.json"]),references=[];
  for(const p of manifest.parts) {
    const body=cache[p.name],part=JSON.parse(body);
    add("input-part-binding:"+p.name,stable(H(body))===stable({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob})&&stable(part.references.map(r=>r.id))===stable(p.reference_ids));
    references.push(...part.references);
  }
  const input={...manifest.input_meta,references};
  add("complete-reconstructed-input",stable(H(JSON.stringify(input,null,2)+"\n"))===stable(manifest.complete_input_pin)&&references.length===input.reference_count);
  if(artifactChecks.some(c=>!c.ok))throw Error("Complete input reconstruction mismatch");
  const report=JSON.parse(cache["COMBINED_REVIEW.json"]);
  const source=checkSource(input,H),contract=checkReport(input,report,source,H);
  add("exact-saved-source-result",stable(source)===stable(JSON.parse(cache["CHECKS.json"])));
  add("exact-saved-report-result",stable(contract)===stable(JSON.parse(cache["REPORT_CHECKS.json"])));
  const artifactFailed=artifactChecks.filter(c=>!c.ok).length;
  return {schema:"p196-returned-independent-review-reproduction-v1",
    status:source.failed||contract.failed||artifactFailed?"REPRODUCTION_FAILED":"RETURNED_SOURCE_REPRODUCTION_PASS",
    source,report_contract:contract,artifact_checks:artifactChecks,
    source_passed:source.passed,report_passed:contract.passed,artifact_passed:artifactChecks.length-artifactFailed,
    failed:source.failed+contract.failed+artifactFailed,
    execution:"Returned complete CommonJS review code with a read-only ordinary-text adapter",
    author_checker_executions:0,old_math_suites_executed:0,lean_executions:0,parser_evaluations:0,
    original_requests:0,archive_requests:0,opaque_body_reads:0,native_acceptance:false};
}
module.exports={runReturned};
