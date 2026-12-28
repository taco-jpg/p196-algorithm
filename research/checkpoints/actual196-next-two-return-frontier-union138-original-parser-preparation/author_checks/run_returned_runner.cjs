"use strict";
function run(B){
 const manifest=JSON.parse(B["author_checks/INPUTS_MANIFEST.json"]),hm={exports:{}},cm={exports:{}};
 new Function("module",B["author_checks/hash_runtime.cjs"])(hm);
 new Function("module",B["author_checks/check_source.cjs"])(cm);
 const refs=Object.fromEntries(manifest.references.map(r=>[r.id,{origin:r.origin,pin:r.pin,text:B[r.file]}]));
 const I={schema:"p196-next-two-parser-current-author-input-v1",cfg:manifest.cfg,parser_core:manifest.parser_core,parser_tree:manifest.parser_tree,refs,files:Object.fromEntries(manifest.source_files.map(n=>[n,B[n]])),binding_files:Object.fromEntries(manifest.binding_files.map(n=>[n,B[n]]))};
 const result=cm.exports.verify(I,hm.exports.H),expected=JSON.parse(B["author_checks/CHECKS.json"]);
 if(JSON.stringify(result)!==JSON.stringify(expected))throw Error("Complete current returned result differs");
 return{status:"PASS",checks_passed:result.checks_passed,checks_failed:result.checks_failed,complete_result_exact:true,reference_count:manifest.references.length,parser_invocations:0};
}
module.exports={run};