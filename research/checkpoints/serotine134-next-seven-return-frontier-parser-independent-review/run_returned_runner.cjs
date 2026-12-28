"use strict";
const {H}=require("./hash_runtime.cjs");
const {checkCurrentSevenParserSource}=require("./check_source.cjs");
const {checkSevenParserReport}=require("./check_report.cjs");
function runReturnedReview(files){
  const checks=[],ok=(name,pass)=>{checks.push({name,pass:pass===true});if(!pass)throw Error(name);};
  const norm=v=>Array.isArray(v)?v.map(norm):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])])):v;
  const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b)),pin=r=>({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob});
  const manifest=JSON.parse(files["INPUTS_MANIFEST.json"]);let body="";
  manifest.parts.forEach((p,n)=>{const t=files[p.file];ok("whole_part:"+p.file,typeof t==="string"&&eq(H(t),pin(p)));const x=JSON.parse(t);ok("ordered_part:"+p.file,x.index===n+1&&typeof x.text==="string");body+=x.text;});
  ok("whole_assembled_input",eq(H(body),manifest.complete_input));
  const input=JSON.parse(body),report=JSON.parse(files["PARSER_REVIEW.json"]);
  ok("reference_count",input.references.length===manifest.reference_count);
  ok("reference_bytes",input.references.reduce((n,r)=>n+r.bytes,0)===manifest.reference_bytes);
  ok("returned_source_checker_pin",eq(H(files["check_source.cjs"]),report.reproduction.source_checker_pin));
  ok("returned_report_checker_pin",eq(H(files["check_report.cjs"]),report.reproduction.report_contract_checker_pin));
  ok("returned_hash_runtime_pin",eq(H(files["hash_runtime.cjs"]),report.reproduction.hash_runtime_pin));
  const source=checkCurrentSevenParserSource(input,H),contract=checkSevenParserReport(report,input,H);
  ok("returned_source_result_exact",eq(source,JSON.parse(files["CHECKS.json"])));
  ok("returned_contract_result_exact",eq(contract,JSON.parse(files["REPORT_CONTRACT_CHECKS.json"])));
  ok("all_source_and_contract_checks_pass",source.checks_failed===0&&contract.checks_failed===0);
  return{schema:"p196-serotine134-seven-parser-returned-review-reproduction-v1",status:"RETURNED_SOURCE_AND_REPORT_CHECKS_PASS",source_core:input.source_core,binding:input.binding_core,source_checks_passed:source.checks_passed,report_contract_checks_passed:contract.checks_passed,checks_failed:source.checks_failed+contract.checks_failed,artifact_binding_checks:checks,complete_ordinary_references:input.references.length,complete_input_pin:H(body),parser_function_evaluations:0,actual_parser_invocations:0,synthetic_parser_invocations:0,original_requests:0,archive_requests:0,native_processes:0,opaque_body_reads:0,scope:"Only independent source/report checkers loaded; candidate parser remained inert text."};
}
module.exports={runReturnedReview};
