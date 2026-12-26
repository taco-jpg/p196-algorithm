function verifyChild295FinalMetadata(I){
 "use strict";
 const U=new Function(I.byte_utility+";return P196RawDataBytes;")(), checks=[];
 const id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
 const stable=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
 const eq=(a,b)=>stable(a)===stable(b),keys=x=>Object.keys(x).sort();
 const rec=r=>({bytes:r.bytes,sha256:r.sha256,computed_git_blob:r.git_blob||r.computed_git_blob});
 const same=(a,b)=>eq(rec(a),rec(b));
 const ck=(name,ok)=>{checks.push({name,status:ok?"PASS":"FAIL"});if(!ok)throw new Error(name);};
 ck("metadata boundary reuses the already sealed975 source review",I.source_checks==="b3ec23b5991677e23133fab4b690ae6b24369931"&&I.source_verifier==="fbff27fd9811560ec5ace2b528f849a47eb653ff");
 const expected={
 index:"3b0a899b179c1fef0d5c03fa04407bfbf9306aec",publication:"52d8721650319bf5e18f2f05c3905008872c6be8",
 contract:"a57cf36181830d7402254416032912a4c73b89b2",inverse_view:"9f7ea4b452f7fb523251007467e30233a7c8ba84",
 closure:"d92cfacf66d3701b6175dc7c4a7fe2bdff582679",history:"fb0962c92e50d5f89d550efc335607e40f231e75",
 initial_verifier:"bcee7b899c182d0324aa10985a7fb5e4d89281df",initial_checks:"c53e63c94c83d6050e60b13ee40bab3337f683e3",
 notes:"ac51866a8c341f7b6b45407714bba047d1789c44",verifier:"44309ae046771b81040e6e759fef13afaac41580",
 checks:"d5660761c877024ef5bbf0f3971717cd0e46ea94",input_manifest:"c119fe3eb43666454c850af40c5f3f98f8f86ba3"};
 const rawIds={};
 for(const [name,pin]of Object.entries(expected)){rawIds[name]=id(I.raw[name]);ck("exact final author record "+name,rawIds[name].computed_git_blob===pin);}
 const X=JSON.parse(I.raw.index),P=JSON.parse(I.raw.publication),C=JSON.parse(I.raw.contract),
       L=JSON.parse(I.raw.closure),V=JSON.parse(I.raw.inverse_view),H=JSON.parse(I.raw.history),M=JSON.parse(I.raw.input_manifest),
       S=JSON.parse(I.spec_raw),T=JSON.parse(I.scope_raw);
 ck("selected spec and scope are exactly those reviewed",id(I.spec_raw).computed_git_blob==="22c6721c5ea65044ea0209d532a5d642f1bd983b"&&id(I.scope_raw).computed_git_blob==="821468971a2d208f998f649fda832922410da6ca");
 const selected={"standalone/standalone_gate.py":"c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a","standalone/scope.json":"821468971a2d208f998f649fda832922410da6ca","child295_intake.py":"82fa08f1f6e5b984287047d80305c5abe35a36f8","run_child295.py":"5f4ec12612145acd48a0f6884319eaedd74336f2","original295-spec.json":"22c6721c5ea65044ea0209d532a5d642f1bd983b","run-binding.template.json":"976936a95a88a8418b8a4ebb9a5b1e453eebcd41","collect_child295.py":"c7b6cca37ffad429b827184c03f9345fbe9ef89f"};
 ck("all final index control pins remain unchanged",eq(X.selected_controls,selected));
 ck("seven final contract bodies match selected pin map",eq(Object.fromEntries(Object.entries(C.selected_runtime).map(([n,r])=>[n,r.git_blob])),selected));
 const expectedCurrent=new Map(I.runtime_publication.map(r=>[r.path,r]));
 ck("base publication is exactly30 full reviewed files",expectedCurrent.size===30&&P.selected_runtime_and_input_files===30);
 for(const [path,r] of expectedCurrent){
   const row=P.files.find(x=>x.path===path);
   ck("author publication retains reviewed full file "+path,row!==undefined&&same(row,r));
 }
 ck("publication complete58 paths includes layout and sole index",
   P.files.length===56&&P.total_physical_publication_paths_including_layout_and_index===58&&
   X.publication_files_without_this_index.length===57&&X.complete_physical_path_count_including_this_index===58);
 ck("57 recorded paths are unique and exclude self",new Set(X.publication_files_without_this_index.map(x=>x.path)).size===57&&
   !X.publication_files_without_this_index.some(x=>x.path===X.self_path));
 ck("index publication is exactly56 layout entries plus layout identity",
   eq(P.files,X.publication_files_without_this_index.filter(x=>x.path!==P.publication_layout_path))&&
   same(X.publication_files_without_this_index.find(x=>x.path===P.publication_layout_path),rawIds.publication));
 const known=new Map(I.runtime_publication.map(x=>[(x.git_blob||x.computed_git_blob),rec(x)]));
 for(const part of M.parts)known.set(part.git_blob,rec(part));
 for(const r of Object.values(rawIds))known.set(r.computed_git_blob,r);
 for(const row of X.publication_files_without_this_index)
   ck("complete physical path identity "+row.path,known.has(row.git_blob)&&same(known.get(row.git_blob),row));
 ck("future host activation is explicitly absent",P.activation_paths===null&&P.active_workflow===null&&P.future_base_commit===null&&
   X.future_execution.source_commit===null&&X.future_execution.base_commit===null&&X.future_execution.run_id===null&&
   X.future_execution.job_id===null&&X.future_execution.active_workflow===null&&X.future_execution.native_acceptance===null);
 ck("exact runtime remains unbound without a new runtime request",
   C.readiness.readiness_for_activation===false&&C.readiness.exact_local_runtime_materialization_bound===false&&
   C.readiness.current_source_base_run_job_bound===false&&C.readiness.active_workflow_supplied===false&&
   L.independent_local_runtime.regular_file_count===4672&&L.independent_local_runtime.root===null&&
   L.independent_local_runtime.manifest===S.runtime_precondition.manifest_sha256&&
   L.independent_local_runtime.original_endpoint_acquisition_authorized===false&&L.independent_local_runtime.raw_manifest_body_held===false);
 ck("current and historical artifact requests stay1 and0",X.future_execution.original295_request_budget===1&&
   X.future_execution.original291_request_budget===0&&L.historical_archive.provider_acquisitions===0);
 ck("read closure distinguishes29 published inputs from generated binding",
   L.required_published_current_file_count===29&&L.required_published_current_files.length===29&&
   L.current_read_path_count_including_generated_binding===30&&L.generated_current_root_binding.identity===null);
 const currentPaths=I.runtime_publication.filter(x=>x.filename!=="run-binding.template.json").map(x=>x.path).sort();
 ck("all required current file routes are exactly the reviewed runtime/static set",
   eq(L.required_published_current_files.map(x=>x.path).sort(),currentPaths));
 for(const row of L.required_published_current_files)
   ck("current read identity "+row.path,same(row.record,expectedCurrent.get(row.path)));
 ck("current generated binding has one exact path",
   L.generated_current_root_binding.path===P.publication_directory+"/run-binding.json"&&
   P.current_root_generated_binding_not_part_of_inactive_publication.path===L.generated_current_root_binding.path&&
   P.current_root_generated_binding_not_part_of_inactive_publication.git_blob===null);
 ck("archive closure is fixed485/484 and all35 raw routes",
   L.current_archive.files===485&&L.current_archive.payloads===484&&eq(L.current_archive.artifact,S.parent.artifact)&&
   eq(L.current_archive.raw35_member_routes,S.raw_members));
 ck("archive closure retains all46 sources322 products122 protected paths",
   eq([...L.current_archive.all46_source_routes].sort(),keys(S.all46_source_records))&&
   eq([...L.current_archive.all322_product_routes].sort(),keys(S.all322_product_records))&&
   eq([...L.current_archive.all_fixed_protected_file_routes].sort(),keys(S.complete_current_protected_file_records)));
 ck("same one nested original291 with explicit historical raw routes",
   L.historical_archive.retained_member===S.retained_original291.member&&
   eq(L.historical_archive.raw_member_routes,S.retained_original291.raw_members)&&
   L.historical_archive.temporary_view_retired===true&&L.historical_archive.all_deeper_originals_retained_inside_whole295===true);
 ck("selected read-only projection is93 exact files",
   eq(L.selected_read_only_input_view,{static_files:23,accepted_sources:15,accepted_objects:15,historical291_raw_files:5,current295_raw_files:35,total_files:93,whole_current_ledger_separate_from_historical_ledger:true}));
 ck("source cone metadata is the same25-node37-project-edge DAG",
   L.source_dependency_graph.node_count===25&&L.source_dependency_graph.edge_count===37&&
   eq(L.source_dependency_graph.topological_order,T.topological_order)&&
   eq(L.source_dependency_graph.nodes,T.source_nodes.map(x=>({module:x.module,git_blob:x.git_blob,imports:x.imports}))));
 ck("full inverse view never pretends a computed whole hash was fetched",V.recovery_manifest===expected.input_manifest&&
   V.json_pointer==="/inverse"&&V.whole_inverse_identity_is_assembly_view_only===true&&
   V.file_count===30&&V.stage_count===13&&V.literal_position_count===15&&V.unchanged_exact_copies===22&&
   same(V.assembled_input_identity,M.assembled_identity)&&same(V.full_inverse_identity,M.full_inverse_identity));
 ck("author2246 and inherited1049 identities match the sealed reproduction",
   X.author.passed===2246&&X.author.failed===0&&X.author.historical_source_author1049_reproduces_byte_exactly===true&&
   same(X.author.executable,rawIds.verifier)&&same(X.author.result,rawIds.checks)&&
   same(X.author.complete_input_manifest,rawIds.input_manifest));
 let code=I.raw.initial_verifier;
 const history=[];
 for(const stage of H.stages){
   ck("checker-only exact old span: "+stage.label,code.slice(stage.offset_utf16,stage.offset_utf16+stage.old.length)===stage.old);
   const previous=code;code=code.slice(0,stage.offset_utf16)+stage.new+code.slice(stage.offset_utf16+stage.old.length);
   history.push({stage,previous});
 }
 ck("checker-only two-span forward result exact",code===I.raw.verifier&&H.stages.length===2&&H.no_runtime_source_correction===true&&H.all_thirty_runtime_static_files_unchanged===true);
 for(const row of history.reverse()){
   ck("checker-only exact new span: "+row.stage.label,code.slice(row.stage.offset_utf16,row.stage.offset_utf16+row.stage.new.length)===row.stage.new);
   code=code.slice(0,row.stage.offset_utf16)+row.stage.old+code.slice(row.stage.offset_utf16+row.stage.new.length);
   ck("checker-only reverse stage: "+row.stage.label,code===row.previous);
 }
 ck("checker-only full inverse result exact",code===I.raw.initial_verifier);
 ck("past failing checker is historical, not a controller failure",
   JSON.parse(I.raw.initial_checks).failed===10&&JSON.parse(I.raw.checks).failed===0&&H.initial_failed===10&&H.selected_failed===0);
 ck("notes retain runtime and source-only qualifications",
   I.raw.notes.includes("exact4672-file R95 runtime remains an explicit local prerequisite")&&
   I.raw.notes.includes("No Python interpreter, Python AST, Lean, controller")&&
   I.raw.notes.includes("full artifact-only binding, after receipt, ledger and binary products"));
 return{schema:"p196-child295-final-metadata-independent-checks-v1",status:"PASS",checks:checks.length,results:checks,
   source_checks_reused:975,author2246_not_reexecuted:true,native_ready:false,provider_calls:0,source_mutations:0};
}