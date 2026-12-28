"use strict";
module.exports=function runReturned(F){
 const loadCjs=t=>{const m={exports:{}};new Function("module",t)(m);return m.exports;},H=loadCjs(F["hash_runtime.cjs"]).H,eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pins=JSON.parse(F["ARTIFACT_PINS.json"]).files,bindings=Object.entries(pins).map(([name,pin])=>({name,pass:eq(H(F[name]),pin)}));if(bindings.some(x=>!x.pass))throw Error("Returned artifact pin");
 const M=JSON.parse(F["INPUTS_MANIFEST.json"]),text=M.parts.map((p,i)=>{if(!eq(H(F[p.name]),p.pin))throw Error("Part pin");const c=JSON.parse(F[p.name]);if(c.index!==i+1||c.text.length!==p.characters)throw Error("Part framing");return c.text;}).join("");
 if(!eq(H(text),M.assembled_input))throw Error("Assembled input pin");
 const I=JSON.parse(text),result=loadCjs(F["check_source.cjs"])(I,H);if(result.checks_failed||!eq(result,JSON.parse(F["CHECKS.json"])))throw Error("Conditional source reproduction mismatch");
 return{schema:"p196-native117-two-parser-conditional-returned-v1",source_checks:result.checks_passed,checks_failed:0,whole_result_exact:true,artifact_bindings:bindings,input_parts:M.parts.length,complete_references:Object.keys(I.references).length,parser_function_evaluations:0,originals:0,archives:0,native_processes:0,old_suites:0};
};
