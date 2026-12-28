const {H}=require("./hash_runtime.js");
const {checkNative122}=require("./check_current_source.js");

function n122ReferenceSort(x){return Array.isArray(x)?x.map(n122ReferenceSort):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,n122ReferenceSort(x[k])])):x;}
function runNative122Reproducer(manifest,files){
 const referenceChecks=[],eq=(a,b)=>JSON.stringify(n122ReferenceSort(a))===JSON.stringify(n122ReferenceSort(b));
 if(manifest.schema!=="p196-native122-complete-ordinary-reference-inputs-v1")throw Error("Wrong reference schema");
 if(Object.keys(manifest.references).length!==manifest.reference_count||manifest.reference_count!==89)throw Error("Exact complete89 inputs required");
 for(const[key,origin]of Object.entries(manifest.references)){
  if(typeof files[key]!=="string")throw Error("Missing complete ordinary text "+key);
  const path=origin.path;
  if(!/^[0-9a-f]{40}$/.test(origin.commit)||path.startsWith("/")||path.split("/").includes("..")||/\.(olean|tar|gz|zip)$/.test(path)||/(^|\/)(ORIGINAL_JOB|ORIGINAL_LOG|ORIGINAL_RECEIVER_LOG)/.test(path))throw Error("Forbidden or malformed input boundary "+key);
  const pin=H(files[key]);referenceChecks.push({id:"Complete referenced body "+key,passed:eq(pin,{bytes:origin.bytes,sha256:origin.sha256,git_blob:origin.git_blob})});
 }
 if(referenceChecks.some(x=>!x.passed))throw Error("A complete input pin failed");
 const sourceResult=checkNative122({metadata:manifest.metadata,files,actual_role_leaves:manifest.metadata.actual_role_leaves});
 const parse=key=>JSON.parse(files[key]),sourceContract=parse("current/CONTROL_REVIEW_CONTRACT.json"),boundContract=parse("bound/CONTROL_REVIEW_CONTRACT.json"),sourceReady=parse("current/READINESS.json"),boundReady=parse("bound/READINESS.json"),binding=parse("bound/binding/ACTUAL_SOURCE_BINDING.json"),reported=parse("bound/binding/BINDING_CHECKS.json");
 const source=manifest.source_core,bound=manifest.source_binding_commit,meta=manifest.metadata,roleCount=Object.keys(meta.actual_role_leaves).length;
 const bindingChecks=[
 ["Actual source metadata",meta.actual_source_metadata.sha===source&&meta.actual_source_metadata.tree.sha===binding.source_tree],
 ["Actual sole corrected DATA source parent",meta.actual_source_metadata.parents.length===1&&meta.actual_source_metadata.parents[0].sha===manifest.actual_data_snapshot],
 ["Actual source binding parent",meta.actual_bound_metadata.sha===bound&&meta.actual_bound_metadata.parents.length===1&&meta.actual_bound_metadata.parents[0].sha===source],
 ["Exact two contract identity fields",boundContract.reviewed_commit===source&&boundContract.source_identity_binding_pending===false&&eq({...boundContract,reviewed_commit:null,source_identity_binding_pending:true},sourceContract)],
 ["Exact two readiness identity fields",boundReady.source_core===source&&boundReady.current_source_identity_bound===true&&eq({...boundReady,source_core:null,current_source_identity_bound:false},sourceReady)],
 ["Bound executable and data identity",binding.source_core===source&&binding.actual_data_snapshot===manifest.actual_data_snapshot&&eq(binding.controller_pin,H(files["current/prepare_next_history_gate.py"]))],
 ["Source scope unchanged and unarmed",binding.scope_unchanged===true&&eq(binding.source_scope_pin,H(files["current/scope.json"]))&&parse("current/scope.json").source_commit===null],
 ["No executable or source edits in binding",binding.source_audit_changed===false&&binding.executable_bytes_changed===false],
 ["Actual64 role metadata",roleCount===64&&binding.actual_role_leaf_checks===64],
 ["Current970 source checks",sourceResult.checks_passed===970&&sourceResult.checks_failed===0&&binding.current_author_actual_checks===970],
 ["Fixed scope and current report contract",binding.new_module_count===2&&binding.new_endpoint_count===3&&binding.new_native_stages===6&&binding.accepted_provider_count===122&&binding.current_control_report_schema==="p196-next-two-union122-control-review-v1"],
 ["Reported14 binding checks exact pass",reported.checks_passed===14&&reported.checks_failed===0&&reported.checks.length===14&&reported.checks.every(x=>x.passed===true)],
 ["Two genuine current controls still pending",eq(binding.current_control_reviews_required,["root","independent"])&&binding.current_approval===null&&binding.activation_base===null],
 ["No original opaque native or ref action",binding.original_requests===0&&binding.opaque_body_reads===0&&binding.native_processes===0&&binding.ref_mutations===0]
 ].map(([id,passed])=>({id,passed}));
 const all=[...referenceChecks,...sourceResult.checks,...bindingChecks],failed=all.filter(x=>!x.passed);
 return {schema:"p196-native122-returned-author-reproduction-v1",status:failed.length?"FAIL":"PASS",source_core:source,source_binding_commit:bound,actual_data_snapshot:manifest.actual_data_snapshot,reference_count:referenceChecks.length,complete_input_bytes:manifest.total_complete_input_bytes,source_checks_passed:sourceResult.checks_passed,source_checks_failed:sourceResult.checks_failed,binding_checks_passed:bindingChecks.filter(x=>x.passed).length,binding_checks_failed:bindingChecks.filter(x=>!x.passed).length,checks_passed:all.length-failed.length,checks_failed:failed.length,checks:all,qualification:"This reproducer validates complete ordinary source/metadata references, the current source delta and actual Git bindings. It performs no network, original, opaque, native, accepted-proof or ref operation."};
}

module.exports={runNative122Reproducer};
