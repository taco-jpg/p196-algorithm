function checkPacket(x,P){
 const checks=[];
 function ck(name,ok){checks.push({name,pass:!!ok});}
 const sources=new Map(x.whole_sources.map(s=>[s.module,s]));
 const nodes=new Map(x.current_boundary.nodes.map(s=>[s.module,s]));
 const ownNames=new Set(x.subjects.map(s=>s.module));
 const decls=[...x.own_declarations,...x.retained_defining_contracts];
 const allDecls=new Map(decls.map(d=>[d.qualified_name,d]));
 for(const w of x.whole_sources){
  ck("whole."+w.module+".hash",P.equal(P.textPin(w.full_source),w.source));
  const imports=[...w.full_source.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]);
  ck("whole."+w.module+".imports",P.equal(imports,w.imports));
  if(nodes.has(w.module))ck("whole."+w.module+".binding",P.equal(w.source,nodes.get(w.module).source));
 }
 for(const s of x.subjects){
  ck("own."+s.module+".source",P.equal(P.textPin(s.full_source),s.source));
  ck("own."+s.module+".audits",P.equal(s.full_source.split("\n").filter(t=>t.startsWith("#print axioms")),s.audits.map(a=>a.command)));
  for(const [i,a] of s.audits.entries()){
   const d=s.declarations.find(d=>d.name===a.name);
   ck("own."+s.module+".audit"+i+".declaration",!!d);
   ck("own."+s.module+".audit"+i+".public",d?.visibility!=="private");
   ck("own."+s.module+".audit"+i+".expected",x.ordered_audits.find(v=>v.module===s.module&&v.index===i)?.expected_printed_name===a.qualified_name);
  }
  ck("own."+s.module+".no_untrusted_proof",!/\b(sorry|admit|native_decide)\b/.test(s.full_source));
 }
 for(const d of decls){
  const w=sources.get(d.module),k="decl."+d.module+"."+d.name;
  ck(k+".whole",!!w);
  ck(k+".source",!!w&&P.equal(d.source,w.source));
  ck(k+".body",!!w&&w.full_source.includes(d.full_declaration));
  ck(k+".type",d.full_declaration.startsWith(d.full_type));
  const dp=P.textPin(d.full_declaration); ck(k+".identity",dp.git_blob===d.declaration_identity.git_blob && dp.bytes===d.declaration_identity.bytes && dp.sha256===d.declaration_identity.sha256);
 }
 for(const d of x.selected_defining_contracts)ck("direct."+d.qualified_name,P.equal(d,allDecls.get(d.qualified_name)));
 const sdk=new Set(x.current_boundary.sdk_modules);
 const edges=x.current_boundary.nodes.flatMap(n=>n.imports.map(to=>({from:n.module,to,kind:sdk.has(to)?"OFFICIAL_SDK":"PROJECT"})));
 ck("graph.exact_edges",P.equal(edges,x.current_boundary.edges));
 ck("graph.count_nodes",nodes.size===x.current_boundary.counts.nodes);
 ck("graph.count_project",edges.filter(e=>e.kind==="PROJECT").length===x.current_boundary.counts.project_edges);
 ck("graph.count_sdk",edges.filter(e=>e.kind==="OFFICIAL_SDK").length===x.current_boundary.counts.sdk_edges);
 const order=new Map(x.current_boundary.topological_modules.map((m,i)=>[m,i]));
 for(const e of edges){
  ck("edge."+e.from+"."+e.to+".closed",nodes.has(e.to)||sdk.has(e.to));
  if(nodes.has(e.to))ck("edge."+e.from+"."+e.to+".topological",order.get(e.to)<order.get(e.from));
 }
 ck("graph.no_missing",x.current_boundary.missing.length===0);
 ck("graph.no_cycle",x.current_boundary.cycles.length===0);
 for(const b of x.direct_private_helper_bindings){
  const w=sources.get(b.binding_module),target=sources.get(b.target_module),user=sources.get(b.use_module);
  ck("alias."+b.alias+".binding",!!w&&w.full_source.includes(b.full_binding));
  ck("alias."+b.alias+".owner",!!target&&P.equal(b.target_source,target.source));
  ck("alias."+b.alias+".local",!!user&&user.full_source.includes(b.local_declaration.full_declaration));
  for(const [ri,r]of[b.import_route,b.target_import_route].entries())for(let i=0;i+1<r.length;i++)
   ck("alias."+b.alias+".route"+ri+"."+i,nodes.get(r[i])?.imports.includes(r[i+1]));
 }
 const actual=x.subjects.find(s=>s.role==="ACTUAL"),pure=x.subjects.find(s=>s.role==="PURE");
 ck("caller.105_parameters",x.original_caller.parameter_names.length===105);
 ck("caller.same_early_projection",actual.full_source.includes(x.same_early_binding.expression));
 ck("caller.same_early_type",actual.full_source.includes("p2 z0 y1 J0 J1 J2 J3 J4 A0 A1 :="));
 ck("caller.retains_prior",actual.full_source.includes("prior : Terminal69SixSeventhSevenNinth.OriginalProfile"));
 ck("caller.retains_future_columns",actual.full_source.includes("futurecol,fresh"));
 ck("caller.fresh_four_cuts",["I78.val=H rows base 78 6","I79.val=H rows base 79 6","K0.val=H rows (nextBase base) 0 6","L1.val=H rows (nextBase base) 1 5"].every(t=>actual.full_source.includes(t)));
 ck("caller.wrapped_edge79",actual.full_source.includes("step 79 ((Q rows base 79).take 6) I79.val"));
 ck("caller.early_gate_actual",actual.full_source.includes("col.link1.symm.trans col.early1one"));
 ck("caller.general_six_exclusion",actual.full_source.includes("phase75_not_seven : (Q rows base 69).getD 6 0=6 →"));
 ck("caller.conditional_refinement",actual.full_source.includes("∈[8,9,10]"));
 let restored=x.preservation.actual_after;
 for(const op of x.preservation.actual_reverse){ck("inverse.actual.unique."+op.kind,restored.split(op.text).length===2);restored=restored.replace(op.text,"");}
 ck("inverse.actual.whole",restored===x.preservation.actual_before);
 let p=x.preservation.pure_after;
 for(const op of x.preservation.pure_reverse){ck("inverse.pure.unique",p.split(op.before).length===2);p=p.replace(op.before,op.after);}
 ck("inverse.pure.whole",p===x.preservation.pure_before);
 ck("pure.explicit_zero_add",pure.full_source.includes("simp only [Nat.zero_mod,Nat.zero_add] at image"));
 ck("scope.audit_count",x.ordered_audits.length===22);
 ck("scope.own_count",x.subjects.length===2);
 return {schema:"P196_SIX_SEVEN_EIGHT_FUTURE_STATIC_CHECKS_V1",checks,total:checks.length,failures:checks.filter(c=>!c.pass),scope:"Static source, identity, contract, graph, inverse and binding checks only. No Lean, certificate or provider execution."};
}