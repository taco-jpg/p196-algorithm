const {H}=require("./hash_runtime.js");
const {checkTask16Receiver}=require("./check_source.js");
function stableTask16(x){return Array.isArray(x)?x.map(stableTask16):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stableTask16(x[k])])):x;}
function textTask16(x){return JSON.stringify(stableTask16(x),null,2).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"))+"\n";}
function runTask16ReceiverReproduction(manifest,files,scripts){
 const checks=[],test=(id,v)=>checks.push({id,passed:!!v}),eq=(a,b)=>JSON.stringify(stableTask16(a))===JSON.stringify(stableTask16(b));
 if(manifest.schema!=="p196-task16-binary-receiver-complete-reference-inputs-v1")throw Error("Wrong complete-input schema");
 let bytes=0;
 for(const[key,ref]of Object.entries(manifest.references)){
  if(typeof files[key]!=="string"||!ref.commit.match(/^[0-9a-f]{40}$/)||ref.path.startsWith("/")||ref.path.includes("\\")||ref.path.split("/").includes("..")||/\.(olean|tar|gz|zip|log)$/i.test(ref.path)||/(^|\/)(ORIGINAL_JOB|ORIGINAL_LOG|ORIGINAL_RECEIVER_LOG)/.test(ref.path))throw Error("Missing or forbidden ordinary input "+key);
  const pin=H(files[key]);bytes+=pin.bytes;test("Full immutable ordinary reference "+key,eq(pin,{bytes:ref.bytes,sha256:ref.sha256,git_blob:ref.git_blob}));
 }
 test("Exactly35 complete reference bodies",Object.keys(manifest.references).length===35&&manifest.reference_count===35&&bytes===manifest.complete_utf8_input_bytes);
 for(const[name,pin]of Object.entries(manifest.script_pins))test("Returned complete script "+name,typeof scripts[name]==="string"&&eq(H(scripts[name]),pin));
 if(checks.some(x=>!x.passed))throw Error("Complete input/script hash mismatch");
 const source=checkTask16Receiver({files,execution_boundary:{receiver_executed:false,original_requests:0,native_processes:0}});
 test("Recomputed source312 exact result",source.checks_passed===312&&source.checks_failed===0&&eq(H(textTask16(source)),manifest.source_result_pin));
 test("Published source result equals returned result",files["current/AUTHOR_CHECKS.json"]===textTask16(source));
 const m=manifest.metadata,b=JSON.parse(files["binding/ACTUAL_SOURCE_BINDING.json"]),bc=JSON.parse(files["binding/BINDING_CHECKS.json"]),mf=JSON.parse(files["current/CURRENT_FILE_MANIFEST.json"]),plan=JSON.parse(files["current/RECEIVE_PLAN.json"]),contract=JSON.parse(files["current/REVIEW_CONTRACT.json"]);
 test("Actual source identity",m.source_core==="15e9c46605993eb726b2900c5f449265e07c95a2"&&m.source_commit.sha===m.source_core&&m.source_commit.tree.sha===m.source_tree&&b.source_core===m.source_core&&b.source_core_tree===m.source_tree);
 test("Actual sole inactive parent5c781",eq(m.source_commit.parents.map(x=>x.sha),["5c7810f318212de6b41be858fc4132f6d1aca79e"])&&b.approved_source_parent==="5c7810f318212de6b41be858fc4132f6d1aca79e");
 test("Exact17 source-only additions",m.source_changes.length===17&&m.source_changes.every(x=>x.status==="added"&&x.path.startsWith(m.source_prefix+"/"))&&eq(m.source_changes,b.actual_source_changes));
 test("Complete17 current source leaves",Object.keys(m.source_leaves).length===17&&eq(m.source_leaves,b.actual_source_leaves));
 for(const[name,leaf]of Object.entries(m.source_leaves))test("Actual source leaf "+name,leaf.path===m.source_prefix+"/"+name&&leaf.type==="blob"&&leaf.mode==="100644"&&leaf.sha===H(files["current/"+name]).git_blob&&leaf.bytes===H(files["current/"+name]).bytes);
 test("Exact16 nonself manifest bodies",mf.manifest_self_excluded===true&&mf.complete_nonself_file_count===16&&Object.keys(mf.files).length===16);
 for(const[name,pin]of Object.entries(mf.files))test("Exact current source manifest "+name,eq(H(files["current/"+name]),pin));
 test("Binding actual sole source parent",m.bound_commit.sha===m.bound_core&&m.bound_commit.tree.sha===m.bound_tree&&eq(m.bound_commit.parents.map(x=>x.sha),[m.source_core]));
 test("Binding has exactly two additive leaves",m.bound_changes.length===2&&m.bound_changes.every(x=>x.status==="added")&&eq(m.bound_changes.map(x=>x.path).sort(),["binding/ACTUAL_SOURCE_BINDING.json","binding/BINDING_CHECKS.json"].map(x=>m.source_prefix+"/"+x).sort()));
 test("Current controller source authority",b.current_review_report_source_commit===m.source_core&&b.source_identity_binding_pending===false&&b.source_author==="V1 /root/v1_minimal_review");
 test("Current report schema exact",b.current_report_schema===contract.report_schema&&contract.report_schema==="p196-one-bundle-task16-binary-receiver-control-review-v1");
 test("Actual prepared review contract origin",b.prepared_review_contract_origin.commit===m.source_core&&b.prepared_review_contract_origin.path===m.source_prefix+"/REVIEW_CONTRACT.json"&&eq(H(files["current/REVIEW_CONTRACT.json"]),{bytes:b.prepared_review_contract_origin.bytes,sha256:b.prepared_review_contract_origin.sha256,git_blob:b.prepared_review_contract_origin.git_blob})&&contract.reviewed_source_commit===null);
 for(const[name,field]of [["receive_originals.py","receiver_pin"],["validate_originals.py","validator_pin"],["workflow_candidate.yml.txt","workflow_pin"],["RECEIVE_PLAN.json","prepared_plan_pin"],["NativeGate.stage.py.txt","literal_stage_pin"],["cases/run-52229843513/CASE.json","current_case_pin"]])test("Actual binding pin "+name,eq(H(files["current/"+name]),b[field]));
 test("Published27 binding checks consistent",bc.checks_passed===27&&bc.checks_failed===0&&bc.checks.length===27&&bc.checks.every(x=>x.passed)&&b.current_binding_checks===27);
 test("Distinct current controls unresolved",b.current_independent_controls_required===2&&b.source_author_excluded===true&&plan.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&plan.root_review===null&&plan.independent_review===null);
 test("Complete checker code current binding",eq(H(scripts["check_source.js"]),b.source_checker_pin)&&b.source_author_checks===312);
 test("Ordinary inputs only with closed originals",manifest.boundary.original_endpoint_requests===0&&manifest.boundary.original_parser_executions===0&&manifest.boundary.receiver_executed===false&&manifest.boundary.native_processes===0&&manifest.boundary.ref_mutations===0);
 const all=[...source.checks,...checks],failures=all.filter(x=>!x.passed);
 return {schema:"p196-task16-binary-receiver-returned-author-reproduction-v1",status:failures.length?"FAIL":"AUTHOR_SOURCE_COMPLETE_CURRENT_CONTROLS_PENDING",checks_passed:all.length-failures.length,checks_failed:failures.length,source_checks:source.checks_passed,complete_reference_count:manifest.reference_count,original_published_binding_checks:27,current_binding_and_reference_checks:checks.length,checks:all,failures,receiver_executed:false,validator_executed_on_originals:false,original_parser_reexecuted:false,native_processes:0,original_endpoint_requests:0,accepted_proof_replays:0,ref_mutations:0,original196_status:"UNDECIDED"};
}
module.exports={runTask16ReceiverReproduction};
