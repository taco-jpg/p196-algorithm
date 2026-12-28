const {H}=require("./hash_runtime.js");
const {checkNext3}=require("./check_current_source.js");

function reproductionStable(x){return Array.isArray(x)?x.map(reproductionStable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,reproductionStable(x[k])])):x;}
function runNext3Reproducer(manifest,files){
 const checks=[],eq=(a,b)=>JSON.stringify(reproductionStable(a))===JSON.stringify(reproductionStable(b)),check=(id,passed)=>checks.push({id,passed:!!passed}),parse=key=>JSON.parse(files[key]);
 if(manifest.schema!=="p196-next-three-union122-complete-ordinary-reference-inputs-v1"||manifest.reference_count!==74||Object.keys(manifest.references).length!==74)throw Error("Exact74 ordinary references required");
 for(const[key,origin]of Object.entries(manifest.references)){
  if(typeof files[key]!=="string")throw Error("Missing complete ordinary text "+key);
  if(!/^[0-9a-f]{40}$/.test(origin.commit)||origin.path.startsWith("/")||origin.path.includes("\\")||origin.path.split("/").includes("..")||/\.(olean|tar|gz|zip|log)$/i.test(origin.path)||/(^|\/)(ORIGINAL_JOB|ORIGINAL_LOG|ORIGINAL_RECEIVER_LOG)/.test(origin.path))throw Error("Forbidden input boundary "+key);
  check("Complete referenced ordinary body "+key,eq(H(files[key]),{bytes:origin.bytes,sha256:origin.sha256,git_blob:origin.git_blob}));
 }
 if(checks.some(row=>!row.passed))throw Error("A complete referenced input pin failed");
 const source=checkNext3({metadata:manifest.metadata,files}),m=manifest.metadata,sc=parse("current/CONTROL_REVIEW_CONTRACT.json"),bc=parse("bound/CONTROL_REVIEW_CONTRACT.json"),sr=parse("current/READINESS.json"),br=parse("bound/READINESS.json"),binding=parse("bound/binding/ACTUAL_SOURCE_BINDING.json"),scope=parse("current/scope.json"),coreChecks=parse("current/AUTHOR_CHECKS.json");
 check("Returned source result exactly equals saved core author result",eq(source,coreChecks)&&source.checks_passed===1441&&source.checks_failed===0);
 check("Actual current executable source identity",m.actual_source_metadata.sha===m.source_core&&m.source_core==="1e8a8f2deaea2ce5109c5e8a2a894ff677789bcb"&&m.actual_source_metadata.tree.sha===binding.source_tree);
 check("Actual source sole DATA parent",m.actual_source_metadata.parents.length===1&&m.actual_source_metadata.parents[0].sha===m.actual_data_snapshot);
 check("Actual documentary binding identity",m.actual_bound_metadata.sha===m.source_binding_commit&&m.source_binding_commit==="4318bf90d6474095a2bfbf0cab65b8c2d00ecdc5"&&m.actual_bound_metadata.parents.length===1&&m.actual_bound_metadata.parents[0].sha===m.source_core);
 const expectedContract=JSON.parse(JSON.stringify(sc));expectedContract.reviewed_commit=m.source_core;expectedContract.source_identity_binding_pending=false;
 check("Only two contract identity fields change",eq(expectedContract,bc)&&sc.reviewed_commit===null&&sc.source_identity_binding_pending===true);
 const expectedReady=JSON.parse(JSON.stringify(sr));expectedReady.source_core=m.source_core;expectedReady.current_source_identity_bound=true;
 check("Only two readiness identity fields change",eq(expectedReady,br)&&sr.source_core===null&&sr.current_source_identity_bound===false);
 check("Actual binding complete controller pin",eq(binding.controller_pin,H(files["current/prepare_next_history_gate.py"])));
 check("Actual binding complete unarmed scope pin",eq(binding.source_scope_pin,H(files["current/scope.json"]))&&scope.source_commit===null&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null);
 check("Binding retains exact3/7/9/122/125",binding.new_module_count===3&&binding.new_endpoint_count===7&&binding.new_native_stages===9&&binding.accepted_provider_count===122&&binding.prospective_provider_count===125);
 check("Binding retains61/64/1441 counts",binding.input_pin_count===61&&binding.current_role_count===64&&binding.current_author_source_checks===1441&&binding.actual_role_leaf_checks===64);
 check("Binding does not claim current controls",binding.current_approval===null&&binding.activation_base===null&&eq(binding.current_control_reviews_required,["root","independent"])&&binding.current_control_report_schema==="p196-next-three-union122-control-review-v1");
 let chainTree=m.actual_source_metadata.tree.sha;const components=[];for(const edge of m.source_prefix_path_chain){if(edge.parent_tree_sha!==chainTree)throw Error("Actual source prefix chain mismatch");chainTree=edge.sha;components.push(edge.path);}
 check("Actual executable preparation tree",components.join("/")===m.prefix&&chainTree===binding.source_prep_tree);
 check("Actual core exact17 modified files",m.actual_source_changes.base===m.actual_data_snapshot&&m.actual_source_changes.head===m.source_core&&m.actual_source_changes.files.length===17&&m.actual_source_changes.files.every(row=>row.status==="modified"&&row.filename.startsWith(m.prefix+"/")&&manifest.references["current/"+row.filename.slice(m.prefix.length+1)]?.git_blob===row.sha));
 const expectedBound={"CONTROL_REVIEW_CONTRACT.json":"modified","READINESS.json":"modified","binding/ACTUAL_SOURCE_BINDING.json":"added","binding/BINDING_CHECKS.json":"added"};
 check("Actual bound exact2 modified plus2 added documents",m.actual_binding_changes.base===m.source_core&&m.actual_binding_changes.head===m.source_binding_commit&&m.actual_binding_changes.files.length===4&&m.actual_binding_changes.files.every(row=>row.filename.startsWith(m.prefix+"/")&&expectedBound[row.filename.slice(m.prefix.length+1)]===row.status&&manifest.references["bound/"+row.filename.slice(m.prefix.length+1)]?.git_blob===row.sha));
 check("Actual64 role leaves available",Object.keys(m.actual_role_leaves).length===64&&Object.keys(bc.roles).length===64);
 for(const[role,row]of Object.entries(bc.roles)){const leaf=m.actual_role_leaves[role];check("Actual current role Git leaf "+role,!!leaf&&leaf.full_path===row.path&&leaf.sha===row.git_blob&&leaf.size===row.bytes&&leaf.mode==="100644"&&leaf.type==="blob");}
 const identityChecks=parse("bound/binding/BINDING_CHECKS.json");check("Saved binding12 current checks",identityChecks.checks_passed===12&&identityChecks.checks_failed===0&&identityChecks.checks.length===12&&identityChecks.checks.every(row=>row.passed));
 check("Exact ordinary input aggregate bytes",Object.values(manifest.references).reduce((n,r)=>n+r.bytes,0)===manifest.complete_utf8_input_bytes);
 check("Reference-only input boundary",manifest.boundary.ordinary_utf8_only===true&&manifest.boundary.original_endpoint_requests===0&&manifest.boundary.original_log_body_reads===0&&manifest.boundary.archive_body_reads===0&&manifest.boundary.opaque_body_reads===0&&manifest.boundary.native_processes===0&&manifest.boundary.accepted_proof_replays===0&&manifest.boundary.ref_mutations===0);
 const all=source.checks.concat(checks),failed=all.filter(row=>!row.passed);
 return {schema:"p196-next-three-union122-author-reproduction-v1",status:failed.length?"AUTHOR_REPRODUCTION_FAILED":"AUTHOR_REPRODUCED_CONTROLS_PENDING",checks_passed:all.filter(row=>row.passed).length,checks_failed:failed.length,source_checks:source.checks_passed,reference_count:manifest.reference_count,actual_role_count:64,checks:all,failures:failed,source_core:m.source_core,binding_commit:m.source_binding_commit,original_requests:0,opaque_body_reads:0,native_processes:0,accepted_proof_replays:0,ref_mutations:0,qualification:"Complete ordinary references reproduce the exact current source/API/delta author checks and actual identity/role bindings. This is not an independent runtime control or a native acceptance."};
}

module.exports={runNext3Reproducer};
