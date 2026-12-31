function reviewLateAccepted(ctx,H) {
  const rows=[],findings=[];
  function check(id,ok,detail){rows.push({id,pass:!!ok});if(!ok)findings.push({id,detail});}
  function pinEq(a,b){return !!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;}
  const a=ctx.api,whole=new Map(a.whole_sources.map(s=>[s.module,s]));
  const own=a.subjects[0],source=whole.get(own.module).full_source;
  check("own.complete_pin",pinEq(H.textPin(source),own.source));
  check("own.no_placeholder_or_kernel_replay",!(/\bsorry\b|\badmit\b|\bnative_decide\b|\bdecide\s*\+kernel/.test(source)));
  check("own.exact_imports",H.equal([...source.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),own.imports));
  check("own.exact_options",H.equal(source.split("\n").filter(l=>l.startsWith("set_option ")),own.options));
  check("own.exact_audit_order",H.equal(source.split("\n").filter(l=>l.startsWith("#print axioms ")),own.audits.map(x=>x.command)));
  check("own.public_audits",own.audits.every(x=>a.own_declarations.some(d=>d.name===x.name&&d.visibility==="public"&&d.qualified_name===x.qualified_name)));
  check("own.audit_count",own.audits.length===8);
  check("own.full105_type",a.original_caller.retained_witness_count===105&&H.equal(a.original_caller.ordered_witnesses,ctx.parent.original_caller.ordered_witnesses));
  const original=a.own_declarations.find(d=>d.name==="OriginalProfile");
  const oldOriginal=ctx.parent.own_declarations.find(d=>d.module.endsWith("EighthExcludedActual")&&d.name==="OriginalProfile");
  check("own.unchanged105_header",original.full_type===oldOriginal.full_type);
  const ordered=a.original_caller.ordered_witnesses.join(" ");
  check("own.literal_prior",original.full_declaration.includes("prior : Terminal5TenEightEighthExcluded.OriginalProfile width rows base "+ordered));
  check("own.same_wrapped_rows",original.full_declaration.includes("late : LateProfile rows (nextBase base)"));
  const pub=a.own_declarations.find(d=>d.name.startsWith("caps_phase57_"));
  const oldPub=ctx.parent.own_declarations.find(d=>d.module.endsWith("EighthExcludedActual")&&d.name==="caps_phase57_five_seventeen_four69two_seventh69_six_seven_eight_high_eighth_refined_values_profile");
  check("own.unchanged_public_hypotheses",pub.full_type.replace(pub.name,oldPub.name)===oldPub.full_type);
  check("own.reuses_exact_old_tuple",pub.full_declaration.includes("obtain ⟨"+a.original_caller.ordered_witnesses.join(",")+",old⟩"));
  check("own.no_new_finite_inlets",a.original_caller.new_original_cut_witnesses.length===0&&a.original_caller.new_original_coefficient_witnesses.length===0);
  const reg=new Map(ctx.registry.map(r=>[r.module,r]));
  for(const s of a.whole_sources){
    check("source.pin:"+s.module,pinEq(H.textPin(s.full_source),s.source));
    check("source.imports:"+s.module,H.equal([...s.full_source.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),s.imports));
    if(reg.has(s.module))check("source.accepted:"+s.module,pinEq(reg.get(s.module).source,s.source));
  }
  const declarations=[...a.own_declarations,...a.retained_defining_contracts],identities=new Set();
  for(const d of declarations){
    const key=d.module+"::"+d.qualified_name,s=whole.get(d.module);
    check("decl.unique:"+key,!identities.has(key));identities.add(key);
    check("decl.source:"+key,!!s&&pinEq(s.source,d.source));
    check("decl.full_body:"+key,!!s&&s.full_source.includes(d.full_declaration));
    check("decl.full_type:"+key,d.full_declaration.includes(d.full_type));
    check("decl.body_identity:"+key,pinEq(H.textPin(d.full_declaration),d.declaration_identity));
    if(Number.isInteger(d.source_start_utf16))check("decl.offset:"+key,!!s&&s.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);
  }
  for(const d of a.direct_defining_contracts){
    const key=d.module+"::"+d.qualified_name;
    check("direct.exact:"+key,declarations.some(c=>c.module===d.module&&c.qualified_name===d.qualified_name&&c.full_type===d.full_type&&c.full_declaration===d.full_declaration&&pinEq(c.source,d.source)));
  }
  const graph=a.current_boundary,by=new Map(graph.nodes.map(n=>[n.module,n]));
  check("graph.root",by.has(graph.root)&&graph.root===own.module);
  check("graph.no_missing",graph.missing.length===0);
  check("graph.no_cycles",graph.cycles.length===0);
  const edgeSet=new Set(graph.edges.map(e=>e.from+"->"+e.to)),rank=new Map(graph.topological_modules.map((m,i)=>[m,i]));
  for(const n of graph.nodes){
    if(n.status==="ACCEPTED1093_RESTORE_ONLY"){
      const r=reg.get(n.module);
      check("graph.accepted_pin:"+n.module,!!r&&pinEq(r.source,n.source));
      check("graph.accepted_imports:"+n.module,!!r&&H.equal(r.imports,n.imports));
      check("graph.accepted_object:"+n.module,!!r&&H.equal(r.object,n.accepted_object));
    }
    for(const imp of n.imports){
      check("graph.edge:"+n.module+"->"+imp,edgeSet.has(n.module+"->"+imp));
      check("graph.target:"+n.module+"->"+imp,imp==="Std"||imp==="Lean"||by.has(imp));
      if(imp!=="Std"&&imp!=="Lean")check("graph.order:"+n.module+"->"+imp,rank.get(imp)<rank.get(n.module));
    }
    if(whole.has(n.module))check("graph.whole:"+n.module,pinEq(whole.get(n.module).source,n.source));
  }
  check("graph.modules_count",graph.nodes.length===a.counts.project_modules);
  check("graph.project_edges_count",graph.edges.filter(e=>e.kind==="project").length===a.counts.project_edges);
  check("graph.sdk_edges_count",graph.edges.filter(e=>e.kind==="SDK").length===a.counts.sdk_edges);
  const inverse=ctx.inverse;
  check("inverse.new_source",pinEq(inverse.addition.after,own.source)&&inverse.addition.full_after===source&&inverse.addition.before===null);
  let forward=inverse.preserved_partial.full_source;
  for(const [i,e] of inverse.preserved_partial.forward.entries()){
    check("inverse.forward_unique:"+i,forward.split(e.before).length===2);
    check("inverse.forward_offset:"+i,forward.indexOf(e.before)===e.offset_utf16);
    forward=forward.replace(e.before,e.after);
  }
  check("inverse.forward_whole",forward===source);
  let backward=source;
  for(const [i,e] of inverse.preserved_partial.inverse.entries()){
    check("inverse.reverse_unique:"+i,backward.split(e.before).length===2);
    backward=backward.replace(e.before,e.after);
  }
  check("inverse.reverse_whole",backward===inverse.preserved_partial.full_source&&pinEq(H.textPin(backward),inverse.preserved_partial.source));
  for(const n of ["refine_high_port","high_port_equations","caps_phase33_high_profile","caps_phase33_high45_correlation","caps_phase49_strict_third_range","profile_original",pub.name]){
    const d=a.own_declarations.find(d=>d.name===n);
    check("inverse.preserved_complete_declaration:"+n,backward.includes(d.full_declaration));
  }
  check("status.parent_peer_exact",pinEq(a.parent.closed_peer,ctx.closedEighthPeer));
  check("status.seventh_peer_exact",pinEq(a.parent.closed_seventh_peer,ctx.closedSeventhPeer));
  check("status.no_acceptance_claim",a.status==="SOURCE_ONLY_UNCOMPILED_OUTSIDE_NATIVE67_INDEPENDENT_PEER_PENDING");
  check("execution.zero",Object.values(a.execution).every(v=>v===0));
  return{schema:"P196_THIRD8_LATE_ACCEPTED_AUTHOR_STATIC_CHECKS_V1",status:findings.length?"FINDINGS":"STATIC_CHECKS_CLOSED",source:own.source,checks:rows.length,passed:rows.length-findings.length,findings,rows,qualification:"Text/hash/type/import/projection bindings only; no Lean/source/provider/classifier execution and no independent mathematical peer claim."};
}
