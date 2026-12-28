"use strict";
function run(files){
 const load=(name)=>{if(typeof files[name]!=="string")throw Error("Missing returned artifact "+name);return files[name];};
 const hm={exports:{}};new Function("module",load("hash_runtime.cjs"))(hm);const H=hm.exports.H;
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);let artifact_checks=0;
 const expectations=JSON.parse(load("EXECUTION_EXPECTATIONS.json"));
 for(const[n,p]of Object.entries(expectations.files)){if(!same(H(load(n)),p))throw Error("Returned artifact pin "+n);artifact_checks++;}
 const manifest=JSON.parse(load("INPUTS_MANIFEST.json"));let raw="";
 for(let i=0;i<manifest.parts.length;i++){const p=manifest.parts[i],text=load(p.file);if(!same(H(text),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}))throw Error("Input fragment pin");const f=JSON.parse(text);if(f.part!==i+1)throw Error("Input fragment order");raw+=f.fragment;artifact_checks++;}
 if(!same(H(raw),manifest.serialized_input_pin))throw Error("Whole input pin");artifact_checks++;
 const I=JSON.parse(raw),sm={exports:{}},bm={exports:{}};new Function("module",load("check_source.cjs"))(sm);new Function("module",load("check_binding.cjs"))(bm);
 const source=sm.exports.verify(I,H),binding=bm.exports.verifyBinding(I,H);
 if(source.checks_failed||binding.checks_failed)throw Error("Current source/binding failure");
 if(!same(source,JSON.parse(load("CHECKS.json")))||!same(binding,JSON.parse(load("BINDING_CHECKS.json"))))throw Error("Returned check mismatch");
 return {source_checks_passed:source.checks_passed,binding_checks_passed:binding.checks_passed,checks_failed:0,artifact_checks,reference_count:I.references.length,source_commit:I.current_metadata.commit.sha,binding_commit:I.binding.commit.sha,original_parser_invocations:0,archive_requests:0,native_processes:0};
}
module.exports={run};
