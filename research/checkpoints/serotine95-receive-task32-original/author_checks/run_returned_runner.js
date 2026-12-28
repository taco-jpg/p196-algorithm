function runReturnedTask32Receiver(packet, bodies){
 function moduleOf(code){const module={exports:{}};Function("module","exports",code)(module,module.exports);return module.exports;}
 const H=moduleOf(packet["hash_runtime.js"]).H,checker=moduleOf(packet["check_source.js"]),input=JSON.parse(packet["INPUT_REFERENCES.json"]);
 const groups={core:{},prior:{},external:{},binding:{}},referenceChecks=[];
 for(const r of input.references){
   const raw=bodies[r.id],pin=typeof raw==="string"?H(raw):null;
   const pass=!!pin&&pin.bytes===r.bytes&&pin.sha256===r.sha256&&pin.git_blob===r.git_blob;
   referenceChecks.push({name:r.id+" "+r.group+"/"+r.name,pass});
   if(!pass)throw Error("Whole reference identity: "+r.id);
   if(!groups[r.group]||Object.prototype.hasOwnProperty.call(groups[r.group],r.name))throw Error("Reference group collision");
   groups[r.group][r.name]=raw;
 }
 if(referenceChecks.length!==37||input.reference_count!==37)throw Error("Complete reference set");
 const result=checker.checkTask32Receiver(groups.core,groups.prior,groups.external,H);
 const bindModule=moduleOf(groups.binding["binding/check_binding.js"]);
 const binding=JSON.parse(groups.binding["binding/ACTUAL_SOURCE_BINDING.json"]),commit=JSON.parse(groups.binding["binding/ACTUAL_GIT_COMMIT.json"]);
 const bindResult=bindModule.checkTask32Binding(binding,commit,groups.core,H);
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const checks=[
  {name:"whole source/data result reproduced",pass:same(result,JSON.parse(packet["CHECK_RESULTS.json"]))},
  {name:"whole actual binding result reproduced",pass:same(bindResult,JSON.parse(groups.binding["binding/BINDING_CHECKS.json"]))},
  {name:"all current checks pass",pass:result.checks_failed===0&&bindResult.checks_failed===0},
  {name:"actual source and binding identities",pass:input.source_commit===binding.source_commit&&input.binding_commit==="3afac67e247da431e213d54477badc0d131c7886"},
  {name:"one full endpoint with retained123 only",pass:result.full_endpoint_count===1&&result.historical_provider_count===123&&binding.retention_performed===false}
 ];
 if(checks.some(x=>!x.pass))throw Error("Returned receiver reproduction mismatch: "+JSON.stringify(checks));
 return{schema:"p196-task32-receiver-returned-author-reproduction-v1",source_commit:binding.source_commit,binding_commit:input.binding_commit,
 source_checks_passed:result.checks_passed,binding_checks_passed:bindResult.checks_passed,reference_checks_passed:referenceChecks.length,reproduction_checks_passed:checks.length,
 total_checks_passed:result.checks_passed+bindResult.checks_passed+referenceChecks.length+checks.length,checks_failed:0,
 complete_reference_count:input.reference_count,complete_reference_bytes:input.complete_reference_bytes,reference_checks:referenceChecks,reproduction_checks:checks,
 original_requests:0,original_parser_invocations:0,archive_requests:0,opaque_body_reads:0,native_processes:0,accepted_proof_replays:0,ref_mutations:0};
}
if(typeof module!=="undefined")module.exports={runReturnedTask32Receiver};
