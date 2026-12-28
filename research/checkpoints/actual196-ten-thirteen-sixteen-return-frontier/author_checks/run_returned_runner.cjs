"use strict";
function runReturned(files,H,run){
 const manifest=JSON.parse(files["author_checks/INPUTS_MANIFEST.json"]),checks=[];
 const verify=(id,ok)=>{checks.push({id,pass:!!ok});if(!ok)throw Error(id);};
 const eq=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const fragments=manifest.parts.map((p,i)=>{
  verify("part-pin:"+i,eq(H(files[p.path]),p));
  const j=JSON.parse(files[p.path]);verify("part-index:"+i,j.index===i&&j.total===manifest.part_count);return j.fragment;
 });
 const text=fragments.join("");verify("combined-input-pin",eq(H(text),manifest.combined_pin));
 const input=JSON.parse(text);verify("complete-reference-count",input.records.length===manifest.reference_count);
 const result=run(input,H);verify("source-api-pass",result.failed===0);
 return {preparation_checks:checks,preparation_passed:checks.length,preparation_failed:0,source_result:result,native_acceptance:false,lean_execution:false};
}
if(typeof module!=="undefined")module.exports={runReturned};
