const {H}=require("./hash_runtime.js");
const {checkRetry16}=require("./check_current_source.js");
function stableResult(x){return Array.isArray(x)?x.map(stableResult):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stableResult(x[k])])):x;}
function runRetryReproducer(manifest,files){
 const checks=[],eq=(a,b)=>JSON.stringify(stableResult(a))===JSON.stringify(stableResult(b)),test=(id,p)=>checks.push({id,passed:!!p}),meta=manifest.metadata;
 if(manifest.schema!=="p196-next-three-task16-binary-retry-reference-inputs-v1"||manifest.reference_count!==78||Object.keys(manifest.references).length!==78)throw Error("Exact78 complete references required");
 for(const[key,origin]of Object.entries(manifest.references)){
  if(typeof files[key]!=="string")throw Error("Missing complete ordinary text "+key);
  if(!/^[0-9a-f]{40}$/.test(origin.commit)||origin.path.startsWith("/")||origin.path.includes("\\")||origin.path.split("/").includes("..")||/\.(olean|tar|gz|zip|log)$/i.test(origin.path)||/(^|\/)(ORIGINAL_JOB|ORIGINAL_LOG|ORIGINAL_RECEIVER_LOG)/.test(origin.path))throw Error("Forbidden original/opaque input "+key);
  test("Complete referenced input "+key,eq(H(files[key]),{bytes:origin.bytes,sha256:origin.sha256,git_blob:origin.git_blob}));
 }
 if(checks.some(x=>!x.passed))throw Error("Whole reference pin failed");
 const group=p=>Object.fromEntries(Object.entries(files).filter(([k])=>k.startsWith(p+"/")).map(([k,v])=>[k.slice(p.length+1),v])),baseline=group("baseline"),current=group("current"),bound=group("bound");
 const source=checkRetry16({baseline,current,metadata:{parent_scope:files["parent/scope.json"]}});
 test("Exact recorded910 author checks",eq(source,JSON.parse(current["retry-task16/AUTHOR_CHECKS.json"]))&&source.checks_passed===910&&source.checks_failed===0);
 const contract=JSON.parse(current["CONTROL_REVIEW_CONTRACT.json"]),boundContract=JSON.parse(bound["CONTROL_REVIEW_CONTRACT.json"]),readiness=JSON.parse(current["READINESS.json"]),boundReadiness=JSON.parse(bound["READINESS.json"]),binding=JSON.parse(bound["binding/ACTUAL_SOURCE_BINDING.json"]),bindingChecks=JSON.parse(bound["binding/BINDING_CHECKS.json"]);
 for(const[name,row]of Object.entries(contract.roles)){
  const leaf=meta.actual_role_leaves[name];test("Actual current Git role "+name,leaf?.full_path===row.path&&leaf.type==="blob"&&leaf.mode==="100644"&&leaf.sha===row.git_blob&&leaf.size===row.bytes);
 }
 test("Actual64 current role leaves",Object.keys(meta.actual_role_leaves).length===64);
 test("Actual source core and DATA ancestry",meta.source_commit_metadata.sha===meta.source_core&&meta.source_core==="65194f8a1a949a994deab4d84d8315c98649cb70"&&meta.source_commit_metadata.tree.sha==="c04df9b4d9629ac5953f1e787247a6e36955dfae"&&eq(meta.source_commit_metadata.parents.map(p=>p.sha),[meta.actual_data]));
 test("Actual bound identity and sole source parent",meta.bound_commit_metadata.sha===meta.source_bound&&meta.source_bound==="a1e9d5a9f0e5eb3515c811cc3748d3d63ab1b8d4"&&eq(meta.bound_commit_metadata.parents.map(p=>p.sha),[meta.source_core]));
 test("Actual DATA and corrected genuine lineage",meta.actual_data==="2388eb80c7b24e49d7ac070480df084971ec6a48"&&meta.data_commit_metadata.sha===meta.actual_data&&eq(meta.data_commit_metadata.parents.map(p=>p.sha),["d8d2c1804776877cdaa5ba378e44bd22dd5b6c05"]));
 test("Exactly24 source changes20MOD4ADD",meta.source_changes.length===24&&meta.source_changes.filter(x=>x.status==="modified").length===20&&meta.source_changes.filter(x=>x.status==="added").length===4&&meta.source_changes.every(x=>x.path.startsWith(meta.prefix+"/")));
 test("Exactly four documentary binding modifications",meta.binding_changes.length===4&&meta.binding_changes.every(x=>x.status==="modified")&&eq(meta.binding_changes.map(x=>x.path.slice(meta.prefix.length+1)).sort(),["CONTROL_REVIEW_CONTRACT.json","READINESS.json","binding/ACTUAL_SOURCE_BINDING.json","binding/BINDING_CHECKS.json"].sort()));
 const cb=JSON.parse(JSON.stringify(boundContract));cb.reviewed_commit=null;cb.source_identity_binding_pending=true;
 test("Contract changes identity flags only",JSON.stringify(cb,null,2)+"\n"===current["CONTROL_REVIEW_CONTRACT.json"]&&boundContract.reviewed_commit===meta.source_core&&boundContract.source_identity_binding_pending===false);
 const rb=JSON.parse(JSON.stringify(boundReadiness));rb.source_core=null;rb.current_source_identity_bound=false;
 test("Readiness changes identity flags only",JSON.stringify(rb,null,2)+"\n"===current["READINESS.json"]&&boundReadiness.source_core===meta.source_core&&boundReadiness.current_source_identity_bound===true);
 test("Binding document actual complete source roles",binding.source_core===meta.source_core&&binding.source_core_tree===meta.source_commit_metadata.tree.sha&&binding.source_prefix_tree===meta.source_prefix_tree&&eq(binding.actual_runtime_roles,meta.actual_role_leaves));
 test("Binding document exact program and contract pins",eq(binding.source_core_controller_pin,H(current["prepare_next_history_gate.py"]))&&eq(binding.source_core_contract_pin,H(current["CONTROL_REVIEW_CONTRACT.json"]))&&eq(binding.bound_contract_pin,H(bound["CONTROL_REVIEW_CONTRACT.json"])));
 test("Binding document exact readiness pins",eq(binding.source_core_readiness_pin,H(current["READINESS.json"]))&&eq(binding.bound_readiness_pin,H(bound["READINESS.json"])));
 test("Current binding12 separately attributed",bindingChecks.checks_passed===12&&bindingChecks.checks_failed===0&&bindingChecks.checks.every(c=>c.passed)&&binding.binding_checks===12);
 test("Current source910 and selection58 attributed",binding.source_author_checks===910&&binding.source_selection_checks===58);
 test("Original source and genuine body equality",files["origin/source.lean.txt"]===current["sources/OneSixHighThirdIncomingBound.lean.txt"]&&files["origin/genuine.json"]===current["source-reviews/OneSixHighThirdIncomingBound/COMBINED_REVIEW.json"]);
 test("Prior actual baseline controller pin",JSON.parse(files["historical/INPUTS.json"]).metadata.source_core===meta.baseline_runtime&&meta.baseline_runtime==="1e8a8f2deaea2ce5109c5e8a2a894ff677789bcb");
 const all=[...source.checks,...checks],failures=all.filter(x=>!x.passed);return{schema:"p196-next-three-task16-binary-retry-returned-author-v1",status:failures.length?"FAIL":"SOURCE_PREPARED_CURRENT_CONTROLS_PENDING",checks_passed:all.length-failures.length,checks_failed:failures.length,source_checks:910,complete_input_checks:78,actual_role_checks:64,current_binding_checks:checks.length-78-64,checks:all,failures,boundary:manifest.boundary,native_acceptance:false,original196_status:"UNDECIDED"};
}
module.exports={runRetryReproducer};
