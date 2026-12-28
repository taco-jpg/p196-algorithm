const {H}=require("./hash_runtime.js");
const {checkTask19Repair}=require("./check_source.js");
function runReturned(files,manifest,expected){
 const keys=Object.keys(manifest.references);if(keys.length!==manifest.reference_count||JSON.stringify(Object.keys(files).sort())!==JSON.stringify(keys.slice().sort()))throw Error("Exact reference keys");
 let bytes=0;for(const key of keys){const actual=H(files[key]),expected=manifest.references[key];if(["bytes","sha256","git_blob"].some(k=>actual[k]!==expected[k]))throw Error("Whole reference pin "+key);bytes+=actual.bytes;}
 if(bytes!==manifest.complete_utf8_input_bytes)throw Error("Complete reference byte sum");
 const result=checkTask19Repair(files);if(result.checks_failed!==0||JSON.stringify(result)!==JSON.stringify(expected))throw Error("Exact returned checker");
 return{schema:"p196-task19-std-wrapper-print-returned-author-reproduction-v1",status:"PASS_SOURCE_ONLY",source_checks_passed:result.checks_passed,whole_reference_checks:keys.length,contract_checks:3,checks_passed:result.checks_passed+keys.length+3,checks_failed:0,complete_input_bytes:bytes,old_arithmetic_suites:0,original_invocations:0,native_processes:0,ref_mutations:0};
}
module.exports={runReturned};
