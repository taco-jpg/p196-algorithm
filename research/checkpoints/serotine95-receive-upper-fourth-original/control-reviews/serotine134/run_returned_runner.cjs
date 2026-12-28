"use strict";
module.exports=function runReturned(read){
 const load=name=>{const m={exports:{}};Function("module","exports",read(name))(m,m.exports);return m.exports;};
 const H=load("hash_runtime.cjs").hashText,check=load("check_current.cjs"),contract=load("check_report.cjs");
 const manifest=JSON.parse(read("INPUTS_MANIFEST.json")),artifact=[],A=(name,ok)=>{artifact.push({name,pass:ok===true});if(!ok)throw Error(name);};
 let raw="";
 for(const [i,p]of manifest.parts.entries()){
  const t=read(p.name),pin=H(t),part=JSON.parse(t);A("whole returned input part "+p.name,pin.bytes===p.bytes&&pin.sha256===p.sha256&&pin.git_blob===p.git_blob&&part.index===i+1);raw+=part.chunk;
 }
 const full=H(raw);A("whole assembled input",full.bytes===manifest.raw_input_pin.bytes&&full.sha256===manifest.raw_input_pin.sha256&&full.git_blob===manifest.raw_input_pin.git_blob);
 const inputs=JSON.parse(raw),source=check(inputs,H),expected=JSON.parse(read("CHECKS.json"));
 A("returned current source result",JSON.stringify(source)===JSON.stringify(expected)&&source.failed===0);
 const report=JSON.parse(read("CONTROL_REVIEW.json")),reportChecks=contract(report,inputs,source,H);
 A("returned report contract",reportChecks.failed===0&&JSON.stringify(reportChecks)===read("REPORT_CHECKS.json").trim());
 A("report complete input manifest",report.input_manifest.pin.bytes===H(read("INPUTS_MANIFEST.json")).bytes&&report.input_manifest.pin.sha256===H(read("INPUTS_MANIFEST.json")).sha256);
 return {schema:"p196-serotine134-upper-fourth-returned-review-v1",source_passed:source.passed,source_failed:source.failed,report_passed:reportChecks.passed,report_failed:reportChecks.failed,artifact_checks_passed:artifact.length,artifact_checks_failed:0,reference_count:inputs.references.length,reference_bytes:inputs.references.reduce((s,r)=>s+r.pin.bytes,0),artifact_checks:artifact,operations:source.operations};
};