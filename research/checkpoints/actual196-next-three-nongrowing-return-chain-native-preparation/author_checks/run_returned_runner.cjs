"use strict";
function runReturnedSource(manifest,texts,metadata,H,U,checkSelectedSources){
 const referenceChecks=[];
 function check(id,pass){referenceChecks.push({id,pass:Boolean(pass)});}
 check("metadata.pin",["bytes","sha256","git_blob"].every(k=>H(JSON.stringify(metadata,null,2)+"\n")[k]===manifest.metadata_pin[k]));
 check("metadata.source-identity",metadata.source_commit.sha===manifest.source_core&&metadata.source_commit.parents.length===1&&metadata.source_commit.parents[0].sha===metadata.previous_source_commit.sha);
 for(const ref of manifest.references){
  const body=texts[ref.id];
  check("reference."+ref.id,typeof body==="string"&&["bytes","sha256","git_blob"].every(k=>H(body)[k]===ref[k]));
 }
 if(referenceChecks.some(x=>!x.pass))return {checks_passed:referenceChecks.filter(x=>x.pass).length,checks_failed:referenceChecks.filter(x=>!x.pass).length,reference_checks:referenceChecks};
 const group=name=>Object.fromEntries(Object.entries(manifest.groups[name]).map(([k,id])=>[k,texts[id]]));
 const baseline=group("baseline"),result=checkSelectedSources({files:group("current"),external:group("external"),baseline_union:baseline.baseline_union,source_review_contract:baseline.source_review_contract,prefix:manifest.source_prefix,source_core:manifest.source_core},H,U);
 return {schema:"p196-nongrowing-return-chain-returned-source-author-v1",source_core:manifest.source_core,scope:result.scope,source_checks_passed:result.checks_passed,reference_checks_passed:referenceChecks.filter(x=>x.pass).length,checks_passed:result.checks_passed+referenceChecks.filter(x=>x.pass).length,checks_failed:result.checks_failed+referenceChecks.filter(x=>!x.pass).length,source_checks:result.checks,reference_checks:referenceChecks,current_runtime_approval:false,native_acceptance:false,original_requests:0,original_parser_invocations:0,native_processes:0,accepted_proof_replays:0};
}
module.exports={runReturnedSource};
