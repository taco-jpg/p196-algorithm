const {H}=require("./hash_runtime.js");
const {checkReceiver122}=require("./check_source.js");
function stableValue(x){return Array.isArray(x)?x.map(stableValue):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stableValue(x[k])])):x;}
function runReceiverReproduction(manifest,files){
 const tests=[],eq=(a,b)=>JSON.stringify(stableValue(a))===JSON.stringify(stableValue(b)),test=(id,p)=>tests.push({id,passed:!!p}),meta=manifest.metadata;
 if(manifest.schema!=="p196-native122-two-receiver-complete-reference-inputs-v1"||Object.keys(manifest.references).length!==40)throw Error("Exactly forty complete ordinary references required");
 let total=0;
 for(const[key,o]of Object.entries(manifest.references)){
  if(typeof files[key]!=="string"||!o.commit.match(/^[0-9a-f]{40}$/)||o.path.startsWith("/")||o.path.includes("\\")||o.path.split("/").includes("..")||/\.(olean|tar|gz|zip|log)$/i.test(o.path)||/(^|\/)(ORIGINAL_JOB|ORIGINAL_LOG|ORIGINAL_RECEIVER_LOG)/.test(o.path))throw Error("Missing or forbidden complete ordinary input "+key);
  const p=H(files[key]);total+=p.bytes;test("Whole immutable reference "+key,eq(p,{bytes:o.bytes,sha256:o.sha256,git_blob:o.git_blob}));
 }
 if(tests.some(x=>!x.passed))throw Error("Whole input reference mismatch");
 test("Complete forty-reference byte total",manifest.reference_count===40&&total===manifest.complete_utf8_input_bytes&&total===1504979);
 const source=checkReceiver122({files,metadata:meta});
 test("Fresh source416 exact recorded result",source.checks_passed===416&&source.checks_failed===0&&eq(H(JSON.stringify(source,null,2)+"\n"),manifest.fresh_source_result_pin));
 const binding=JSON.parse(files["bound/binding/ACTUAL_SOURCE_BINDING.json"]),bc=JSON.parse(files["bound/binding/BINDING_CHECKS.json"]),contract=JSON.parse(files["current/REVIEW_CONTRACT.json"]),plan=JSON.parse(files["current/RECEIVE_PLAN.json"]);
 test("Actual bound identity and sole source parent",meta.bound_commit==="e348c4249fbdaed93a69bc8fce63f5061205d198"&&meta.bound_commit_metadata.sha===meta.bound_commit&&meta.bound_commit_metadata.tree.sha===meta.bound_tree&&eq(meta.bound_commit_metadata.parents.map(x=>x.sha),[meta.source_core]));
 test("Binding changes are exactly two additions",meta.bound_changes.length===2&&meta.bound_changes.every(x=>x.status==="added")&&eq(meta.bound_changes.map(x=>x.path).sort(),["binding/ACTUAL_SOURCE_BINDING.json","binding/BINDING_CHECKS.json"].map(n=>meta.source_prefix+"/"+n).sort()));
 test("Actual source identity and report authority",binding.source_core===meta.source_core&&binding.source_core_tree===meta.source_tree&&binding.current_review_report_source_commit===meta.source_core&&binding.source_identity_binding_pending===false);
 test("Actual source author and approved parent",binding.source_author==="Native117 /root/native117_retry"&&binding.approved_source_parent===meta.approved_inactive_parent);
 test("All actual source leaf bindings",eq(binding.actual_source_leaves,meta.actual_source_leaves)&&eq(binding.actual_source_changes,meta.actual_source_changes));
 for(const[name,field]of [["receive_originals.py","receiver_pin"],["validate_originals.py","validator_pin"],["workflow_candidate.yml.txt","workflow_pin"],["RECEIVE_PLAN.json","prepared_plan_pin"],["NativeGate.stage.py.txt","literal_stage_pin"],["cases/run-52218702024/CASE.json","current_case_pin"]])test("Bound complete current file "+name,eq(binding[field],H(files["current/"+name])));
 test("Prepared contract authority remains literal",binding.prepared_review_contract_origin.commit===meta.source_core&&binding.prepared_review_contract_origin.path===meta.source_prefix+"/REVIEW_CONTRACT.json"&&eq({bytes:binding.prepared_review_contract_origin.bytes,sha256:binding.prepared_review_contract_origin.sha256,git_blob:binding.prepared_review_contract_origin.git_blob},H(files["current/REVIEW_CONTRACT.json"]))&&contract.reviewed_source_commit===null);
 test("Current strict control schema and reviewer boundary",binding.current_report_schema===contract.report_schema&&binding.current_independent_controls_required===2&&binding.source_author_excluded===true&&contract.two_distinct_non_author_reviewers_required===true);
 test("Prepared source remains unarmed",plan.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&["activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"].every(k=>plan[k]===null));
 test("Current12 binding checks separately attributed",bc.checks_passed===12&&bc.checks_failed===0&&bc.checks.every(x=>x.passed)&&binding.current_binding_checks===12);
 test("Fresh416 and historical354 remain distinct",binding.fresh_source_author_checks===416&&binding.original_published_author_checks===354&&source.previous_checker_reexecuted===false&&binding.recovery_disclosure===meta.recovery_disclosure);
 test("Exact exported current source checker binding",eq(binding.fresh_source_checker_pin,manifest.source_checker_pin));
 const all=[...source.checks,...tests],failures=all.filter(x=>!x.passed);
 return{schema:"p196-native122-two-receiver-returned-author-reproduction-v1",status:failures.length?"FAIL":"AUTHOR_SOURCE_COMPLETE_CURRENT_CONTROLS_PENDING",checks_passed:all.length-failures.length,checks_failed:failures.length,fresh_source_checks:416,complete_reference_checks:40,current_binding_checks:tests.length-40,original_published_source_checks:354,original_checker_reexecuted:false,checks:all,failures,recovery_disclosure:meta.recovery_disclosure,boundary:manifest.boundary,receiver_executed:false,native_processes:0,original196_status:"UNDECIDED"};
}
module.exports={runReceiverReproduction};
