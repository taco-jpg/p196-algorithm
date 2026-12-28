"use strict";
const {hashText}=require("./hash_runtime.cjs");
const source=require("./check_source.cjs");
const binding=require("../binding/check_binding.cjs");
function materialize(payload){
 const refs=new Map(payload.references.map(r=>[r.id,r]));
 const get=id=>{const r=refs.get(id);if(!r)throw Error("Missing complete reference "+id);return {id,commit:r.origin.commit,path:r.origin.path,url:r.origin.url,text:payload.bodies[r.body_id],pin:r.pin};};
 const a=payload.assembly,m=a.maps,M=k=>Object.fromEntries(Object.entries(m[k]).map(([n,id])=>[n,get(id).text])),meta=k=>JSON.parse(get(a.metadata[k]).text);
 const current=M("current"),boundFiles=M("binding_files");
 const input={prefix:a.prefix,baseline_prefix:a.baseline_prefix,current,baseline:M("baseline"),source_refs:Object.fromEntries(Object.entries(m.source_refs).map(([n,id])=>[n,get(id)])),data_commit:a.data_commit,data_tree:a.data_tree,data_subtree:a.data_subtree,cache_tree:a.cache_tree,new_cache_origins:a.new_cache_origins.map(r=>r.reference?{...r,text:get(r.reference).text}:r),received_descriptor:get(m.received_descriptor),received_case:get(m.received_case),received_bodies:Object.fromEntries(Object.entries(m.received_bodies).map(([k,id])=>[k,get(id)])),actual_data_tree:meta("actual_data_tree"),actual_cache_tree:meta("actual_cache_tree"),actual_baseline_tree:meta("actual_baseline_tree"),action_boundary:a.action_boundary};
 const bi={binding:JSON.parse(boundFiles["binding/ACTUAL_SOURCE_BINDING.json"]),actual_tree:meta("actual_core_tree"),commit:meta("actual_core_commit"),source_file_pins:a.source_file_pins,core_contract:JSON.parse(current["CONTROL_REVIEW_CONTRACT.json"]),bound_contract:JSON.parse(boundFiles["CONTROL_REVIEW_CONTRACT.json"]),core_readiness:JSON.parse(current["READINESS.json"]),bound_readiness:JSON.parse(boundFiles["READINESS.json"])};
 return {input,binding_input:bi};
}
function verifyReferences(payload){
 const cache=new Map(),checks=[];
 for(const r of payload.references){
  const text=payload.bodies[r.body_id];if(!cache.has(r.body_id))cache.set(r.body_id,hashText(text));
  const p=cache.get(r.body_id),origin=r.origin;
  const pinOK=["bytes","sha256","git_blob"].every(k=>p[k]===r.pin[k]);
  const locationOK=origin.kind==="git-file"?/^[a-f0-9]{40}$/.test(origin.commit)&&typeof origin.path==="string"&&origin.url==="https://raw.githubusercontent.com/taco-jpg/p196-algorithm/"+origin.commit+"/"+origin.path:origin.kind==="git-api-response"&&origin.url.startsWith("https://api.github.com/repos/taco-jpg/p196-algorithm/git/");
  checks.push({id:r.id,pass:pinOK&&locationOK});
 }
 return{checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,failures:checks.filter(x=>!x.pass).map(x=>x.id),checks};
}
function verifyPayload(payload){
 const reference=verifyReferences(payload);
 if(reference.checks_failed)throw Error("Complete input pin mismatch: "+reference.failures.join(","));
 const {input,binding_input}=materialize(payload),s=source.verify(input),b=binding.verify(binding_input);
 return {schema:"p196-next-eight-complete-returned-reproduction-v1",status:s.checks_failed+b.checks_failed?"FAIL":"SOURCE_AND_BINDING_CHECKS_PASS_NATIVE_PENDING",checks_passed:s.checks_passed+b.checks_passed+reference.checks_passed,checks_failed:s.checks_failed+b.checks_failed+reference.checks_failed,components:{source:s.checks_passed,binding:b.checks_passed,ordinary_references:reference.checks_passed},source:s,binding:b,reference,native_execution:false,original_requests:0,archive_requests:0,opaque_body_reads:0,ref_mutations:0};
}
module.exports={materialize,verifyReferences,verifyPayload};
