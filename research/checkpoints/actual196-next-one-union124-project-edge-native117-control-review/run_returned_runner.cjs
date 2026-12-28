"use strict";
function runEdgeReview(manifest,referenceTexts,metadata,Hbase,U,checkEdgeRepair,checkEdgeBinding){
 const memo=new Map(),H=s=>{if(!memo.has(s))memo.set(s,Hbase(s));return memo.get(s);},referenceChecks=[],check=(id,p)=>referenceChecks.push({id,pass:Boolean(p)});
 check("metadata.complete-pin",["bytes","sha256","git_blob"].every(k=>H(JSON.stringify(metadata,null,2)+"\n")[k]===manifest.metadata_pin[k]));
 check("metadata.actual-source",metadata.core.sha===manifest.source_core);
 for(const ref of manifest.references){const s=referenceTexts[ref.id];check("reference."+ref.id,typeof s==="string"&&["bytes","sha256","git_blob"].every(k=>H(s)[k]===ref[k]));}
 const baselineLeaves=Object.fromEntries(metadata.baseline_leaves.map(x=>[x.path,x]));
 for(const a of metadata.baseline_same_body_aliases){const relative=a.path.slice(manifest.source_prefix.length+1),leaf=baselineLeaves[relative],body=referenceTexts[a.reference];check("baseline-alias."+a.name,a.commit===metadata.baseline_core.sha&&leaf?.sha===a.git_blob&&leaf?.size===a.bytes&&["bytes","sha256","git_blob"].every(k=>H(body)[k]===a[k]));}
 if(referenceChecks.some(x=>!x.pass))return {checks_passed:referenceChecks.filter(x=>x.pass).length,checks_failed:referenceChecks.filter(x=>!x.pass).length,reference_checks:referenceChecks};
 const group=n=>Object.fromEntries(Object.entries(manifest.groups[n]).map(([name,id])=>[name,referenceTexts[id]]));
 const core=checkEdgeRepair({source_core:manifest.source_core,prefix:manifest.source_prefix,baseline:group("baseline"),current:group("current"),parent:group("parent"),metadata},H,U);
 const binding=checkEdgeBinding({source_core:manifest.source_core,prefix:manifest.source_prefix,binding_commit:manifest.binding_commit,author_final:manifest.author_final,parser_prefix:manifest.parser_prefix,current:group("current"),binding:group("binding"),parser:group("parser"),author:group("author"),metadata,old_parser:group("old_parser").parser,old_static:group("old_parser").static},H,U);
 return {schema:"p196-native117-project-edge-complete-returned-review-v1",source_core:manifest.source_core,core_checks_passed:core.checks_passed,binding_checks_passed:binding.checks_passed,reference_checks_passed:referenceChecks.filter(x=>x.pass).length,checks_passed:core.checks_passed+binding.checks_passed+referenceChecks.filter(x=>x.pass).length,checks_failed:core.checks_failed+binding.checks_failed+referenceChecks.filter(x=>!x.pass).length,core_checks:core.checks,binding_checks:binding.checks,reference_checks:referenceChecks,current_binding_and_final_verified:binding.checks_failed===0,parser_executed:false,original_requests:0,original_parser_invocations:0,opaque_body_reads:0,native_processes:0,accepted_proof_replays:0};
}
module.exports={runEdgeReview};
