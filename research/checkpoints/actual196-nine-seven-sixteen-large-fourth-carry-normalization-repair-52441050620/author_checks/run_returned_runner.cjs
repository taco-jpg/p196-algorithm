"use strict";
const {H}=require("./hash_runtime.cjs");
const {assemble}=require("./assemble_input.cjs");
const {checkSource}=require("./check_source.cjs");
const {checkBinding}=require("./check_binding.cjs");
function runReturned(readText){
 const manifest=JSON.parse(readText("INPUTS_MANIFEST.json")),{input,checks:inputChecks}=assemble(manifest,readText),s=checkSource(input),b=checkBinding(input);
 if(JSON.stringify(s)!==JSON.stringify(JSON.parse(readText("SOURCE_CHECKS.json")))||JSON.stringify(b)!==JSON.stringify(JSON.parse(readText("BINDING_CHECKS.json"))))throw Error("returned check arrays differ");
 const artifacts=JSON.parse(readText("REPRODUCER_FILES.json")),ac=artifacts.map(x=>({name:x.file,pass:JSON.stringify(H(readText(x.file)))===JSON.stringify(x.pin)}));
 const all=[...s,...b,...inputChecks,...ac],result={schema:"p196-measured-repair-returned-reproduction-v1",source_checks:{passed:s.filter(x=>x.pass).length,failed:s.filter(x=>!x.pass).length},binding_checks:{passed:b.filter(x=>x.pass).length,failed:b.filter(x=>!x.pass).length},complete_input_checks:inputChecks.length,artifact_checks:ac.length,total_passed:all.filter(x=>x.pass).length,total_failed:all.filter(x=>!x.pass).length,execution:"Returned CJS exports through read-only V8 loader; Node CLI supplied separately",lean_invocations:0,native_invocations:0,parser_invocations:0,source_status:"SOURCE_ONLY_UNCOMPILED"};
 if(result.total_failed)throw Error("returned failure "+JSON.stringify(result));return result;
}
module.exports={runReturned};
