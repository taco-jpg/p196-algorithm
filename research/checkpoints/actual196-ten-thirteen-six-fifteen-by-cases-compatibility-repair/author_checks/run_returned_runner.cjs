"use strict";
function runReturned(files,manifest){
 const hm={exports:{}};Function("module","exports",files["hash_runtime.cjs"])(hm,hm.exports);const {H}=hm.exports;
 const artifacts=manifest.artifacts.map(r=>({file:r.file,ok:JSON.stringify(H(files[r.file]))===JSON.stringify(r.pin)}));
 if(artifacts.some(r=>!r.ok))throw Error("Returned artifact mismatch");
 const cm={exports:{}};Function("module","exports","require",files["check_source.cjs"])(cm,cm.exports,n=>{if(n!=="./hash_runtime.cjs")throw Error("Unexpected module "+n);return hm.exports;});
 const result=cm.exports.checkTask38(JSON.parse(files["INPUTS.json"])),expected=JSON.parse(files["CHECKS.json"]);
 if(JSON.stringify(result)!==JSON.stringify(expected)||result.checks_failed)throw Error("Returned current verifier mismatch");
 return{schema:"p196-task38-whole-returned-author-reproduction-v1",source_core:result.source_core,binding_commit:result.binding_commit,
 execution:"Whole returned CJS through read-only pure-JavaScript adapters",checks_passed:result.checks_passed,checks_failed:result.checks_failed,
 artifact_checks_passed:artifacts.filter(r=>r.ok).length,artifact_checks_failed:artifacts.filter(r=>!r.ok).length,exact_saved_result:true,
 result_pin:H(JSON.stringify(result,null,2)+"\n"),artifacts,node_mjs_executed:false,candidate_source_executed:false,old_math_replayed:false,old_scalar_replayed:false,
 original_requested:false,parser_invoked:false,archive_requested:false,opaque_read:false,native_invoked:false,refs_mutated:false,workflow_changed:false};
}
module.exports={runReturned};
