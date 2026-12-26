function verifyEight17Eleventh(input,H,treePin) {
  const checks=[];
  function check(name,passed,details){checks.push({name,passed:Boolean(passed),...(details===undefined?{}:{details})});}
  function equal(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  function imports(body){return [...body.matchAll(/^import[ \t]+([^\n\r]+)/gm)].flatMap(m=>m[1].split("--")[0].trim().split(/\s+/)).filter(Boolean);}
  function checkPin(name,body,pin){const actual=H.textPin(body);for(const k of ["bytes","sha256","git_blob_sha1","mode"])if(Object.prototype.hasOwnProperty.call(pin,k))check(name+"."+k,actual[k]===pin[k],{expected:pin[k],actual:actual[k]});return actual;}
  const p=input.packet,F=p.files,J=path=>JSON.parse(F[path].body);
  const manifest=J("SOURCE_MANIFEST.json"),bindings=J("BODY_BINDINGS.json"),closure=J("EXACT_SOURCE_CLOSURE.json"),api=J("API_BINDINGS.json"),pending=J("PENDING_DEPENDENCY.json"),ep=J("ENDPOINTS.json");
  const paths=Object.keys(F).sort(),actualRows=input.packetTree.tree,actualBlobs=actualRows.filter(x=>x.type==="blob");
  check("candidate.commit",p.commit==="419ad0ddf84413b6c7adf128b5d80e12634d06a0");
  check("candidate.tree",input.commit.tree.sha===p.tree);
  check("candidate.sole_parent",equal(input.commit.parents.map(x=>x.sha),["6bb6084f8b33f7a215a34a890f1ce50932de73d3"]));
  check("packet.files77",paths.length===77);
  check("packet.tree_nontruncated",input.packetTree.truncated===false);
  check("packet.actual77blobs",actualBlobs.length===77);
  check("packet.complete_path_set",equal(paths,actualBlobs.map(x=>x.path).sort()));
  let total=0;
  for(const path of paths){
    const f=F[path],pin=checkPin("body."+path,f.body,f.pin),actual=actualBlobs.find(x=>x.path===path);
    total+=pin.bytes;
    check("body."+path+".complete_read",f.complete_body_read===true);
    check("body."+path+".actual_blob",actual?.sha===pin.git_blob_sha1);
    check("body."+path+".actual_size",actual?.size===pin.bytes);
    check("body."+path+".actual_mode",actual?.mode===pin.mode);
  }
  check("packet.total_bytes",total===1595424,{actual:total});
  const dirs=["",...actualRows.filter(x=>x.type==="tree").map(x=>x.path)];
  const derivedTrees={};
  for(const dir of dirs.slice().sort((a,b)=>(b?b.split("/").length:0)-(a?a.split("/").length:0))){
    const prefix=dir?dir+"/":"",entries=[];
    for(const path of paths){if(path.startsWith(prefix)){const rest=path.slice(prefix.length);if(!rest.includes("/"))entries.push({path:rest,type:"blob",mode:F[path].pin.mode,sha:F[path].pin.git_blob_sha1});}}
    for(const child of dirs){if(!child||child===dir||!child.startsWith(prefix))continue;const rest=child.slice(prefix.length);if(!rest.includes("/"))entries.push({path:rest,type:"tree",mode:"040000",sha:derivedTrees[child]});}
    const derived=treePin(entries,H).git_tree_sha1;derivedTrees[dir]=derived;
    const expected=dir?actualRows.find(x=>x.type==="tree"&&x.path===dir)?.sha:input.packetTree.sha;
    check("tree."+ (dir||"<packet>"),derived===expected,{expected,actual:derived});
  }
  check("packet.subtree",derivedTrees[""]===p.packet_tree);
  for(const [label,t] of Object.entries(input.hierarchy)){check("hierarchy."+label+".not_truncated",t.truncated===false);check("hierarchy."+label+".raw_tree_hash",treePin(t.tree,H).git_tree_sha1===t.sha);}
  check("hierarchy.root_to_research",input.hierarchy.root.tree.find(x=>x.path==="research")?.sha===input.hierarchy.research.sha);
  check("hierarchy.research_to_checkpoints",input.hierarchy.research.tree.find(x=>x.path==="checkpoints")?.sha===input.hierarchy.checkpoints.sha);
  check("hierarchy.checkpoints_to_packet",input.hierarchy.checkpoints.tree.find(x=>x.path==="f86-eight17-eleventh-correlated-source-20261225")?.sha===p.packet_tree);
  check("manifest.rows75",manifest.files===75&&manifest.rows.length===75);
  check("manifest.paths",equal(manifest.rows.map(x=>x.path).sort(),paths.filter(x=>!["SOURCE_MANIFEST.json","BODY_BINDINGS.json"].includes(x))));
  for(const row of manifest.rows)for(const k of ["bytes","sha256","git_blob_sha1","mode"])check("manifest."+row.path+"."+k,F[row.path]?.pin[k]===row[k]);
  check("manifest.total",manifest.total_bytes===manifest.rows.reduce((n,x)=>n+x.bytes,0));
  check("body_bindings.rows76",bindings.files_excluding_self===76&&bindings.rows.length===76);
  check("body_bindings.paths",equal(bindings.rows.map(x=>x.path).sort(),paths.filter(x=>x!=="BODY_BINDINGS.json")));
  for(const row of bindings.rows)for(const k of ["bytes","sha256","git_blob_sha1","mode"])check("bindings."+row.path+"."+k,F[row.path]?.pin[k]===row[k]);
  const compare=input.compare;
  check("delta.73_additions",compare.files.length===73&&compare.files.every(x=>x.status==="added"));
  check("delta.only_packet",compare.files.every(x=>x.filename.startsWith(p.root+"/")));
  check("delta.early_four_unchanged",["draft/OuterElevenTenEightSeventeenEleventhSupport.lean.txt","draft/FullTypeAudit.lean.txt","ENDPOINTS.json","EARLY_SOURCE_FREEZE.json"].every(path=>!compare.files.some(x=>x.filename===p.root+"/"+path)));
  const sourcePath=ep.source.file,auditPath=ep.audit.file,S=F[sourcePath].body,A=F[auditPath].body;
  checkPin("endpoint.source",S,ep.source);checkPin("endpoint.audit",A,ep.audit);
  check("endpoint.module",ep.module==="P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenEleventhSupport");
  check("endpoint17_14",ep.original_binders===17&&ep.original_premises===14&&ep.new_premises===0);
  check("endpoint.five_implications",equal(ep.branch_implications,["U4=9","U5=8","U7=4","U8=9","U9=17"]));
  check("endpoint.exact_full_type",S.includes(ep.full_type+" := by"));
  check("endpoint.literal_audit",A.includes("example\n"+ep.literal_expanded_audit_type+" :=\n  "+ep.endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));
  check("endpoint.public_telescope",ep.public_telescope===input.typeProjection.telescope);
  check("endpoint.expanded_type",ep.literal_expanded_audit_type===input.typeProjection.auditType);
  check("endpoint.support33",ep.literal_support.length===33&&equal(ep.literal_support,input.typeProjection.rows));
  check("endpoint.sole_public_theorem",(S.match(/^theorem /gm)||[]).length===1);
  check("endpoint.sole_project_import",equal(imports(S),[pending.module]));
  check("source.no_proof_holes_or_unsafe",!/\b(?:sorry|admit|native_decide|unsafe)\b/.test(S)&&!/^\s*(?:private\s+)?axiom\b/m.test(S));
  check("source.options_exact",S.includes("set_option autoImplicit false")&&S.includes("set_option Elab.async false")&&S.includes("set_option maxRecDepth 1024")&&S.includes("set_option maxHeartbeats 8000000"));
  const accepted=J("ACCEPTED_INPUTS42.json"),prior=JSON.parse(input.additional.accepted42_prior.body),priorReview=JSON.parse(input.additional.prior_genuine_controls.body);
  check("accepted42.literal_original_manifest",F["ACCEPTED_INPUTS42.json"].body===input.additional.accepted42_prior.body);
  check("accepted42.prior_genuine_review_status",priorReview.status==="PASS_EIGHT18_43_SOURCE_CONTROL_REVIEW_INACTIVE");
  check("accepted42.prior_genuine_candidate",priorReview.candidate.commit==="26c1b7b4f7a639d464f5dc5758f2dcd40f916562");
  check("accepted42.prior_approved_hash",priorReview.approved_immutable_input_sha256["original42/accepted_imports.json"]===F["ACCEPTED_INPUTS42.json"].pin.sha256);
  check("accepted42.exact_count",accepted.imports.length===42);
  const graph={},sourceRows=[];
  for(const row of accepted.imports){
    const original=prior.imports.find(x=>x.module===row.module),path="reference/accepted_sources/"+row.module.replace(/\./g,"/")+".lean.txt",f=F[path];
    check("accepted."+row.module+".complete_record_preserved",equal(row,original));
    check("accepted."+row.module+".source_present",Boolean(f));
    check("accepted."+row.module+".source_bytes",f?.pin.bytes===row.source.bytes);
    check("accepted."+row.module+".source_hash",f?.pin.sha256===row.source.sha256);
    check("accepted."+row.module+".imports",equal(imports(f.body),row.imports));
    check("accepted."+row.module+".closure_imports",equal(imports(f.body),closure.accepted_graph[row.module]));
    graph[row.module]=imports(f.body);
    sourceRows.push({module:row.module,file:path,source:row.source,object:row.object,original_acceptance:row.original_acceptance,current_copy:f.pin});
  }
  graph[pending.module]=imports(F[pending.source.retained_file].body);graph[ep.module]=imports(S);
  check("closure.graph",equal(Object.keys(graph).sort().map(k=>[k,graph[k]]),Object.keys(closure.graph).sort().map(k=>[k,closure.graph[k]])));
  const nodes=Object.keys(graph),projectEdges=nodes.flatMap(m=>graph[m].filter(x=>x!=="Std").map(x=>[m,x])),stdEdges=nodes.flatMap(m=>graph[m].filter(x=>x==="Std").map(x=>[m,x]));
  check("closure44",nodes.length===44&&closure.total_nodes===44);
  check("closure80project",projectEdges.length===80&&closure.project_edges===80);
  check("closure5std",stdEdges.length===5&&closure.standard_edges===5);
  check("closure.no_missing_project_node",projectEdges.every(([,dep])=>nodes.includes(dep)));
  const seen=new Set(),active=new Set(),topological=[],cycles=[];
  function visit(n){if(active.has(n)){cycles.push(n);return;}if(seen.has(n))return;active.add(n);for(const dep of graph[n]||[])if(dep!=="Std")visit(dep);active.delete(n);seen.add(n);topological.push(n);}
  visit(ep.module);
  check("closure.acyclic",cycles.length===0);
  check("closure.all_reachable",seen.size===44&&nodes.every(x=>seen.has(x)));
  check("closure.recorded_topological_order",closure.topological_order.length===44&&new Set(closure.topological_order).size===44&&projectEdges.every(([m,d])=>closure.topological_order.indexOf(d)<closure.topological_order.indexOf(m)));
  check("closure.pending_exact",equal(closure.pending_dependency_modules,[pending.module])&&closure.accepted_inputs===42&&closure.pending_inputs===1&&closure.required_inputs===43);
  check("closure.no_new_object_acceptance",closure.new_object===null&&closure.new_acceptance===null);
  for(const [name,v] of Object.entries(api)){
    if(!v||typeof v!=="object")continue;
    const file=v.file||(name==="pending_seventeen"?pending.source.retained_file:null);
    if(!file)continue;
    checkPin("api."+name,F[file].body,v);
    for(const [decl,header] of Object.entries(v.headers||{}))check("api."+name+"."+decl+".exact_header",F[file].body.includes(header));
    if(v.header)check("api."+name+".exact_full_header",F[file].body.includes(v.header));
    if(v.original_source_authority){const module=file.replace("reference/accepted_sources/","").replace(/\.lean\.txt$/,"").replace(/\//g,".");check("api."+name+".exact_original_authority",equal(v.original_source_authority,accepted.imports.find(x=>x.module===module)?.source));}
  }
  for(const key of ["source","audit","source_review","console_verification"]){const spec=pending[key];const body=F[spec.retained_file].body;const pin=H.textPin(body);for(const k of ["bytes","sha256","git_blob_sha1"])check("pending."+key+"."+k,pin[k]===spec[k]);}
  const pendingReview=J(pending.source_review.retained_file),consoleV=J(pending.console_verification.retained_file),target=consoleV.record_summary.targets[0];
  check("pending.genuine_source_review",pendingReview.schema===1&&pendingReview.status==="PASS_UNCOMPILED"&&pendingReview.source.sha256===pending.source.sha256&&pendingReview.audit.sha256===pending.audit.sha256);
  check("pending.console_three_successes",consoleV.record_summary.stages.length===3&&consoleV.record_summary.stages.every(x=>x.returncode===0));
  check("pending.console_source_audit_object",target.source_sha256===pending.source.sha256&&target.audit_sha256===pending.audit.sha256&&target.object_sha256===pending.observed_object_sha256);
  check("pending.console_no_full_zip_credit",consoleV.full_zip_bytes_verified===false&&consoleV.new_acceptance===null);
  check("pending.no_admission_or_provider",pending.object_provider===null&&pending.new_acceptance===null&&pending.full_zip_custody===null);
  check("pending.null_trace_key",pending.trace===null&&pending.lake_key===null&&target.trace_sha256===null&&target.canonical_replay_key===null);
  const composition=J("PROOF_COMPOSITION.json"),ten=composition.parts.find(x=>x.name==="copied_Ten_transport"),grow=composition.parts.find(x=>x.name==="canonical_growing_adjacency");
  const originalTen=F[pending.source.retained_file].body.slice(ten.original_span.start_utf16,ten.original_span.end_utf16),copiedTen=F[ten.copy.file].body;
  checkPin("composition.original_ten_span",originalTen,ten.original_span);
  check("composition.ten_inverse",copiedTen.slice(0,ten.deleted_span_offset)+ten.exact_deletion+copiedTen.slice(ten.deleted_span_offset)===originalTen);
  check("composition.ten_current_copy",S.includes(copiedTen));
  const copiedGrow=F[grow.copied_block.file].body;
  check("composition.adjacency_exact_origin",input.additional.first_ninth_origin.body.includes(copiedGrow));
  check("composition.adjacency_exact_current",S.includes(copiedGrow));
  check("composition.first_ninth_not_imported",!Object.keys(graph).some(x=>x.includes("NinthFirstSupport")));
  for(const d of input.copiedDeclarations)check("composition.declaration."+d.name,d.exact&&equal(d.current,d.original));
  const pre=J("model/PREEXECUTION_PUBLICATION.json"),execution=J("model/EXECUTION_RECEIPT.json"),result=J("model/RESULT.json");
  for(const row of pre.files){const pin=F["model/"+row.path]?.pin;for(const k of ["bytes","sha256","git_blob_sha1","mode"])check("model.original_copy."+row.path+"."+k,pin?.[k]===row[k]);}
  check("model.preexecution_commit",input.modelCommits.pre.sha===pre.commit&&input.modelCommits.pre.tree.sha===pre.tree);
  check("model.result_is_direct_child",equal(input.modelCommits.result.parents.map(x=>x.sha),[pre.commit]));
  check("model.early_source_is_direct_child",equal(input.modelCommits.early.parents.map(x=>x.sha),[input.modelCommits.result.sha]));
  check("model.script_pin",F["model/enumerate.js"].pin.sha256===execution.script_sha256);
  check("model.result_pin",F["model/RESULT.json"].pin.sha256===execution.result_sha256&&F["model/RESULT.json"].pin.bytes===execution.result_bytes);
  check("model.original_one_execution",execution.new_model_executions===1&&execution.old_model_executions===0&&execution.Lean===0&&execution.native_proof_stages===0);
  check("model.complete_recorded_rows",result.all_rows.length===128&&result.assignments===128&&result.surviving_assignments===61);
  check("model.recorded_support33",equal(result.correlated_cut_support,ep.literal_support)&&result.distinct_correlated_cut_quadruples===33);
  check("model.recorded_projection_only",input.recordedProjection.no_model_function_invoked===true&&input.recordedProjection.recorded_support_matches_rows===true&&input.recordedProjection.stored_survivors===61&&input.recordedProjection.stored_triple_projection===31&&input.recordedProjection.stored_quad_projection===33);
  const author=JSON.parse(input.additional.author_readback.body);
  check("supplement.author_readback_files",author.files===77&&author.total_bytes===total);
  for(const row of author.rows)for(const k of ["bytes","sha256","git_blob_sha1","mode"])check("supplement.author_row."+row.path+"."+k,F[row.path]?.pin[k]===row[k]);
  for(const e of input.earlyChecks)check("early."+e.name,e.passed,e.details);
  const failed=checks.filter(x=>!x.passed);
  return{schema:1,status:failed.length?"FAILED_DATA_CHECKS":"PASS_STATIC_DATA_AND_SOURCE_BINDINGS",check_count:checks.length,passed:checks.length-failed.length,failed,checks,full_body_count:paths.length,total_bytes:total,derived_packet_tree:derivedTrees[""],derived_tree_count:dirs.length,source_rows:sourceRows,graph,project_edges:projectEdges,standard_edges:stdEdges,topological_order:topological,pending_dependency:pending,model_execution_by_reviewer:0,native_execution_by_reviewer:0,original_provider_acquisitions_by_reviewer:0};
}
