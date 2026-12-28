"use strict";
module.exports=function runReturned(input){
 const {H}=require("./hash_runtime.cjs"),checkSource=require("./check_source.cjs"),checkBinding=require("./check_binding.cjs");
 const references=input.references.map(r=>({name:"complete reference "+r.id,pass:JSON.stringify(H(r.text))===JSON.stringify({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob})}));
 const source=checkSource(input,H),binding=checkBinding(input,H),checks=[...source.checks,...binding.checks,...references];
 return {schema:"p196-zero-arm-incoming-receiver-returned-reproduction-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",source_checks_passed:source.checks_passed,source_checks_failed:source.checks_failed,binding_checks_passed:binding.checks_passed,binding_checks_failed:binding.checks_failed,reference_checks_passed:references.filter(x=>x.pass).length,reference_checks_failed:references.filter(x=>!x.pass).length,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,executed_boundary:"Pure CommonJS source/binding verifier and complete ordinary reference hashes. No Python/native/parser/original/archive/ref operation."};
};
