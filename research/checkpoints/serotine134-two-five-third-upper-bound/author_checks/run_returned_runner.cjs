"use strict";
const fs=require("node:fs"),path=require("node:path");
const {H}=require("./hash_runtime.cjs");
const {checkSource}=require("./check_source.cjs");
function runReturned(base=__dirname) {
  const read=f=>fs.readFileSync(path.join(base,f),"utf8");
  const manifest=JSON.parse(read("INPUTS_MANIFEST.json"));
  const chunks=manifest.parts.map(p=>{
    const t=read(p.file),h=H(t);
    if(h.bytes!==p.bytes||h.sha256!==p.sha256||h.git_blob!==p.git_blob)throw new Error("input part pin "+p.file);
    return t;
  });
  const input=JSON.parse(chunks.join(""));
  const actual=checkSource(input),expected=JSON.parse(read("CHECKS.json"));
  if(JSON.stringify(actual)!==JSON.stringify(expected))throw new Error("returned source checks differ");
  if(actual.failed)throw new Error("source checks failed");
  const report=JSON.parse(read("AUTHOR_REPORT.json"));
  if(report.source_commit!==input.identity.source_commit||report.binding_commit!==input.identity.binding_commit||report.current_source_checks.passed!==actual.passed||report.current_source_checks.failed!==0)throw new Error("author report binding");
  const artifacts=JSON.parse(read("ARTIFACT_PINS.json"));
  for(const p of artifacts.files){
    const h=H(read(p.file));
    if(h.bytes!==p.bytes||h.sha256!==p.sha256||h.git_blob!==p.git_blob)throw new Error("artifact pin "+p.file);
  }
  return {status:"RETURNED_SOURCE_AUTHOR_CHECKS_PASS_NATIVE_PENDING",source_commit:input.identity.source_commit,binding_commit:input.identity.binding_commit,source_checks:actual.passed,source_failures:actual.failed,whole_ordinary_inputs:input.ordinary_references.length,complete_input_parts:chunks.length,artifact_bindings:artifacts.files.length,lean_or_native_executions:0,scalar_enumerations:0,old_proof_replays:0,parser_invocations:0};
}
module.exports={runReturned};
if(require.main===module)process.stdout.write(JSON.stringify(runReturned(),null,2)+"\n");
