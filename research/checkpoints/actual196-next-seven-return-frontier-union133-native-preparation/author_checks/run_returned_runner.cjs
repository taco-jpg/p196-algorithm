"use strict";
const {H:rawH}=require("./hash_runtime.cjs");
const sourceCheck=require("./check_source.cjs");
const bindingCheck=require("./check_binding.cjs");
module.exports=function run(input){
 const cache=new Map(),H=t=>{if(!cache.has(t))cache.set(t,rawH(t));return cache.get(t);};
 const refs=new Map(),referenceChecks=[];
 for(const r of input.references){const actual=H(r.text),pass=["bytes","sha256","git_blob"].every(k=>actual[k]===r[k])&&/^[a-f0-9]{40}$/.test(r.commit)&&typeof r.path==="string"&&r.whole_read===true&&!refs.has(r.id);referenceChecks.push({name:"complete ordinary input "+r.id,pass});refs.set(r.id,r);}
 if(referenceChecks.some(c=>!c.pass))throw Error("Complete ordinary reference identity failure");
 const resolve=map=>Object.fromEntries(Object.entries(map).map(([path,id])=>{if(!refs.has(id))throw Error("Missing whole reference "+id);return[path,refs.get(id).text];}));
 const materialized={prefix:input.prefix,files:resolve(input.file_references),baselineFiles:resolve(input.baseline_file_references),bindingFiles:resolve(input.binding_file_references),textFrames:input.textFrames,baselinePathFor:input.baselinePathFor,custody:{descriptor:JSON.parse(refs.get(input.custody_descriptor_reference).text),admission_origin:input.custody_admission_origin},data:input.data,coreCacheTree:input.coreCacheTree};
 const source=sourceCheck(materialized,H),binding=bindingCheck(materialized,H);
 const contracts=[{name:"current source check total",pass:source.checks_passed===input.expected_source_checks.checks_passed&&source.checks_failed===0},{name:"current binding check total",pass:binding.checks_passed===input.expected_binding_checks.checks_passed&&binding.checks_failed===0}];
 const all=[...referenceChecks,...source.checks,...binding.checks,...contracts],failed=all.filter(c=>!c.pass);
 return{schema:"p196-next-seven-return-frontier-returned-author-reproduction-v1",status:failed.length?"FAIL":"PASS",source_commit:input.source_commit,binding_commit:input.binding_commit,reference_checks:referenceChecks,source_checks:source,binding_checks:binding,contract_checks:contracts,checks_passed:all.length-failed.length,checks_failed:failed.length,failed,original_requests:0,archive_requests:0,parser_evaluations:0,native_processes:0,opaque_body_reads:0,qualification:"Only current pure source/data/binding checks are evaluated. This is attributed author evidence; no native or mathematical proof is replayed."};
};
