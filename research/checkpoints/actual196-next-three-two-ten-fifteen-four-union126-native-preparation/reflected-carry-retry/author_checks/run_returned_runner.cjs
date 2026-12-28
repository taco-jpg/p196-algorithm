"use strict";
const {H}=require("./hash_runtime.cjs");
const checker=require("./check_source.cjs");
function run(read){
 const manifest=JSON.parse(read("INPUTS_MANIFEST.json")),pieces={},texts={};let partChecks=0;
 for(const p of manifest.parts){
  const raw=read(p.file),pin=H(raw);if(!["bytes","sha256","git_blob"].every(k=>pin[k]===p[k]))throw new Error("Complete input part pin "+p.file);
  const body=JSON.parse(raw);if(body.segments.length!==p.segment_count)throw new Error("Segment count "+p.file);
  for(const s of body.segments)(pieces[s.key]??=[]).push(s);
  partChecks++;
 }
 for(const r of manifest.references){
  const seq=pieces[r.key].sort((a,b)=>a.offset-b.offset);let text="";
  for(const s of seq){if(s.offset!==text.length)throw new Error("Exact input offset "+r.key);text+=s.text;}
  texts[r.key]=text;
 }
 if(Object.keys(texts).length!==manifest.reference_count)throw new Error("Complete reference count");
 const result=checker.run({constants:manifest.constants,references:manifest.references,texts},H);
 if(result.checks_failed||JSON.stringify(result)!==JSON.stringify(JSON.parse(read("CHECKS.json"))))throw new Error("Returned current checker result");
 const report=JSON.parse(read("AUTHOR_REPORT.json"));
 if(report.checks_passed!==result.checks_passed||report.checks_failed!==0||report.source_commit!==result.source_core||report.binding_commit!==result.binding||report.independent_approval!==false||report.native_acceptance!==false)throw new Error("Exact current author report");
 return {schema:"p196-reflected-carry-retry-returned-reproduction-v1",status:"PASS",current_checks:result.checks_passed,input_part_checks:partChecks,serialization_and_report_checks:3,checks_failed:0,reference_count:manifest.reference_count,reference_bytes:manifest.complete_reference_bytes,source_core:result.source_core,binding:result.binding,original_requests:0,arithmetic_diagnostics_executed:0,old_suites_reexecuted:0,native_processes:0,result};
}
module.exports={run};
