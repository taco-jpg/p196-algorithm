function reviewSevenCellSource(input,hash) {
 const checks=[],ok=(id,pass,detail=null)=>checks.push({id,pass:pass===true,detail});
 const S=input.source,R=JSON.parse(input.request),C=JSON.parse(input.commit),D=JSON.parse(input.directory);
 for(const[name,expect]of Object.entries(input.expected)){
   const pin=hash(input[name]);for(const f of ["bytes","sha256","git_blob"])ok("identity."+name+"."+f,pin[f]===expect[f],{expected:expect[f],actual:pin[f]});
 }
 ok("source.commit",C.sha===input.source_commit,C.sha);
 ok("source.tree",C.tree.sha===input.source_tree,C.tree.sha);
 ok("source.parent",C.parents.length===1&&C.parents[0].sha===input.parent,C.parents);
 for(const[name,pin]of [["Candidate110SevenCellObstruction.lean",input.expected.source],["source_API_review_request.json",input.expected.request]]){
  const r=D.find(x=>x.name===name);ok("source.current_path."+name,!!r&&r.sha===pin.git_blob&&r.size===pin.bytes,r?{sha:r.sha,size:r.size}:null);
 }
 ok("source.exact_import",JSON.stringify(S.split("\n").filter(x=>x.startsWith("import ")))===
  JSON.stringify(["import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"]));
 ok("source.no_candidate_import_or_table",!S.includes("import P196.FoldedDFAMonitor.NativeRefinements.Candidate110Closure")&&!S.includes("Candidate110Model.")&&!/^def (transitions|terminals|model)\b/m.test(S));
 ok("source.namespace",S.includes("namespace "+input.namespace+"\n")&&S.endsWith("end "+input.namespace+"\n"));
 const declared=[...S.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)].map(x=>input.namespace+"."+x[1]);
 ok("source.endpoints",JSON.stringify(declared)===JSON.stringify(R.endpoints),declared);
 const printed=[...S.matchAll(/^#print axioms ([A-Za-z0-9_]+)$/gm)].map(x=>input.namespace+"."+x[1]);
 ok("source.prints",JSON.stringify(printed)===JSON.stringify(R.endpoints),printed);
 for(const[name,span]of Object.entries(input.exact_spans))ok("source.span."+name,S.includes(span),span);
 const block=(s,a,b)=>s.slice(s.indexOf(a),s.indexOf(b,s.indexOf(a)));
 ok("retained.literal_words",block(S,"def seed : Word","/-- The new exact")===block(input.previous_source,"def seed : Word","/-- Only the new literal"));
 ok("retained.word_checks",block(S,"theorem word_checks","/-- The seven cells")===block(input.previous_source,"theorem word_checks","/-- No assignment"));
 ok("retained.word_checks_review_no_replay",input.previous_source_API.status==="PASS_CANDIDATE110_SPLIT21_OBSTRUCTION_SOURCE_API"&&input.previous_source_API.source_sha256===hash(input.previous_source).sha256);
 ok("scope.only_seven_cells",input.equalities.length===7);
 for(let i=0;i<input.equalities.length;i++)ok("scope.cell."+i,S.includes(input.equalities[i]),input.equalities[i]);
 const cells=block(S,"def SevenCells","/-- Closedness");
 ok("scope.no_seed_cell",!cells.includes(" 7 ")&&!cells.includes("final")&&!cells.includes("20"),cells);
 ok("scope.premises",S.split("(hc : Closed M) (hs : Safe M) (hseed : M.accepts seed)").length-1===2);
 ok("scope.arbitrary_machine",S.includes("theorem no_invariant_preserving_seven_cells (M : DFA 21)")&&S.includes("theorem seven_cell_repair_clause (M : DFA 21)"));
 ok("scope.no_bypass",!/\b(sorry|admit|native_decide|run_tac|run_cmd|unsafe)\b/.test(S)&&!/^\s*(axiom|opaque)\b/m.test(S)&&!/\[(extern|implemented_by)/.test(S));
 ok("scope.uncompiled",S.includes("pending its first Lean compilation"));
 ok("scope.not_global_nonexistence",S.includes("not a proof that no\n21-state invariant exists"));
 ok("scope.not_P196_resolution",S.includes("not a resolution of P196"));
 const inv=JSON.parse(input.inventory),req=JSON.parse(input.requirements),index=JSON.parse(input.checkout);
 const rows=new Map(inv.modules.map(x=>[x.module,x])), visited=new Set(),closure=[];
 function visit(m){if(visited.has(m))return;const row=rows.get(m);if(!row)throw new Error("Absent dependency "+m);for(const d of row.direct_p196_imports||[])visit(d);visited.add(m);closure.push(row);}
 visit("P196.FoldedDFAMonitor.FinitePrefixCertificate.Core");
 ok("dependency.closure_count",closure.length===13,closure.map(x=>x.module));
 ok("dependency.no_pending_required_import",closure.every(x=>!x.pending_full&&!x.pending));
 const core=rows.get("P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"),want=R.canonical_dependency.inventory_module;
 for(const f of ["module","source","source_bytes","source_sha256","source_git_blob","object","object_bytes","object_sha256"])
  ok("dependency.core."+f,core[f]===want[f],{expected:want[f],actual:core[f]});
 ok("dependency.Core_source_API",hash(input.Core).sha256===core.source_sha256&&hash(input.Core).git_blob===core.source_git_blob);
 ok("dependency.DFA_source_API",hash(input.DFA).git_blob===R.canonical_dependency.DFA_source.blob&&hash(input.DFA).sha256===R.canonical_dependency.DFA_source.sha);
 for(const row of closure){
   const source=req.contents[row.source_sha256],object=req.contents[row.object_sha256];
   ok("dependency.source_locator."+row.module,!!source&&source.bytes===row.source_bytes&&source.sha256===row.source_sha256&&source.kind==="git_blob",source);
   ok("dependency.object_locator."+row.module,!!object&&object.bytes===row.object_bytes&&object.sha256===row.object_sha256&&object.kind==="artifact_member",object);
 }
 const object=req.contents[core.object_sha256];
 ok("dependency.core_original_artifact",object.artifact_id===17789011542&&object.artifact_sha256==="65b9c0f2f9bc5cd53844e8cdccab90b62ddf778013805fa5055e98824d8f3949",object);
 ok("dependency.core_manifest",object.manifest_name==="full_import_bundle.json"&&object.manifest_sha256==="9888504514086269e9bc9acd783583e9390dde1856f9e4f04b0d5b909689c956");
 ok("dependency.core_member",object.member_relative_to_manifest==="files/lean/.lake/build/lib/lean/P196/FoldedDFAMonitor/FinitePrefixCertificate/Core.olean");
 for(const[name,span]of Object.entries(input.api_spans))ok("dependency.API."+name,input.Core.includes(span),span);
 ok("execution.zero",Object.values(input.execution).every(x=>x===0));
 return {schema:"p196-seven-cell-source-api-new-comparisons-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",counts:{total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length},checks,execution:input.execution,prior_review_replayed:false};
}