
function runReview(payload,rawH){
 const {manifest,bodies,actualMetadata,report,base}=payload, memo=new Map(), H=s=>{if(!memo.has(s))memo.set(s,rawH(s));return memo.get(s);},referenceChecks=[],F={},origins={},descriptors={},bindingBodies={},baseline={};
 for(const r of manifest.references){
  const content=bodies[r.id];if(typeof content!=="string")throw Error("Missing complete body "+r.id);
  const pin=H(content),ok=["bytes","sha256","git_blob"].every(k=>pin[k]===r[k]);referenceChecks.push({name:"complete ordinary reference "+r.id,ok});if(!ok)throw Error("Reference pin "+r.id);
  const record={ref:r.commit,path:r.path,content,hash:pin,complete:true};
  if(r.group==="core")F[r.name]=content;
  else if(r.group==="binding")bindingBodies[r.name]=content;
  else if(r.group==="origin")origins[r.name]=record;
  else if(r.group==="descriptor")descriptors[r.name]=record;
  else if(r.group==="baseline")baseline[r.name]=content;
  else throw Error("Unknown reference group "+r.group);
 }
 if(referenceChecks.length!==manifest.reference_count||manifest.complete_reference_bytes!==manifest.references.reduce((s,r)=>s+r.bytes,0))throw Error("Reference inventory count");
 const results={};
 results.program_graph=checkPrograms(F,baseline.controller,baseline.union,H);
 results.complete_api=checkCurrentAPIs(F,origins,H,base);
 const contract=JSON.parse(bindingBodies["CONTROL_REVIEW_CONTRACT.json"]),binding=JSON.parse(bindingBodies["binding/ACTUAL_SOURCE_BINDING.json"]);
 results.actual_cache_binding=checkCacheBindings(F,origins,actualMetadata,JSON.parse(bindingBodies["binding/ACTUAL_GIT_METADATA.json"]),binding,contract,H,base,results.program_graph);
 results.restoration_protocol=checkRestoration(F,actualMetadata,H,base,results.program_graph,baseline["accepted-restoration-result"],descriptors);
 const sourceChecks=Object.values(results).reduce((s,r)=>s+r.checks_passed,0);
 if(Object.values(results).some(r=>r.checks_failed!==0)||sourceChecks!==3264)throw Error("Current source control checks");
 results.report_contract=checkControlReport(report,contract,F,base,H,sourceChecks);
 return {schema:"p196-v1-next3-independent-returned-control-reproduction-v1",checks_passed:sourceChecks+results.report_contract.checks_passed+referenceChecks.length,checks_failed:0,source_checks:sourceChecks,report_checks:results.report_contract.checks_passed,reference_checks:referenceChecks.length,groups:Object.fromEntries(Object.entries(results).map(([k,r])=>[k,{checks_passed:r.checks_passed,checks_failed:r.checks_failed,checks:r.checks}])),reference_results:referenceChecks,original_requests:0,native_processes:0,accepted_proof_replays:0,author_suite_executions:0,qualification:"Whole returned independent JavaScript source/data checks only. No Python controller, native proof, original parser, archive or opaque-body action."};
}
