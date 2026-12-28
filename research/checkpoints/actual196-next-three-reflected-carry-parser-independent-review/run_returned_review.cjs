"use strict";
function reproduceReturned(files) {
  const moduleFrom=name=>{const m={exports:{}};new Function("module",files[name])(m);return m.exports;};
  const {H}=moduleFrom("hash_runtime.cjs");
  const canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";
  const eq=(a,b)=>canon(a)===canon(b),pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
  const manifest=JSON.parse(files["INPUTS_MANIFEST.json"]),binding=[];
  const requireCheck=(name,pass)=>{binding.push({name,pass:pass===true});if(!pass)throw Error(name);};
  const references=[];
  for(const part of manifest.parts){requireCheck("whole_input_part:"+part.path,eq(H(files[part.path]),pin(part)));const p=JSON.parse(files[part.path]);references.push(...p.references);}
  requireCheck("whole_actual_metadata",eq(H(files[manifest.metadata_file]),manifest.metadata_pin));
  requireCheck("complete_reference_count",references.length===manifest.reference_count);
  requireCheck("complete_reference_bytes",references.reduce((n,r)=>n+r.bytes,0)===manifest.reference_bytes);
  const input={schema:"p196-native117-current-parser-review-inputs-v1",constants:manifest.constants,references,metadata:JSON.parse(files[manifest.metadata_file])};
  const current=moduleFrom("check_parser.cjs").checkParserReview(input,H);
  const report=JSON.parse(files["PARSER_REVIEW.json"]);
  const contract=moduleFrom("check_report.cjs").checkParserReport(report,input,H,current,files["check_parser.cjs"]);
  requireCheck("source_check_serialization",eq(current,JSON.parse(files["CHECKS.json"])));
  requireCheck("report_check_serialization",eq(contract,JSON.parse(files["REPORT_CHECKS.json"])));
  if(current.checks_failed||contract.checks_failed)throw Error("Current review failed");
  return{schema:"p196-native117-returned-parser-source-review-v1",status:"PASS",source_checks_passed:current.checks_passed,report_checks_passed:contract.checks_passed,artifact_binding_checks_passed:binding.length,checks_failed:0,reference_count:references.length,reference_bytes:manifest.reference_bytes,source_checker_pin:H(files["check_parser.cjs"]),report_checker_pin:H(files["check_report.cjs"]),source_input_pin:H(files["INPUTS_MANIFEST.json"]),binding_checks:binding,operations:{candidate_parser_function_evaluations:0,actual_parser_invocations:0,synthetic_parser_invocations:0,old_suite_replays:0,original_requests:0,archive_requests:0,opaque_body_reads:0,native_processes:0,ref_mutations:0}};
}
module.exports={reproduceReturned};
