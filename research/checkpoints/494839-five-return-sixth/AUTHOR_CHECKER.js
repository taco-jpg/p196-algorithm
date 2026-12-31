function reviewEarlyReturnPacket(api, parentHistorical, parentOverlay, registry, selection, consumption, inverse, P) {
  const checks=[];
  const check=(id,ok,detail)=>checks.push({id,ok:!!ok,detail:ok?undefined:detail});
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pinOk=(s,p)=>{const h=P.textPin(s);return h.git_blob===p.git_blob&&h.bytes===p.bytes&&h.sha256===p.sha256;};
  const current=JSON.parse(JSON.stringify(parentHistorical));
  for(const u of parentOverlay.updates){
    const path=u.path.slice(1).split("/");let o=current;
    for(const k of path.slice(0,-1))o=o[k];
    const k=path[path.length-1];
    check("overlay.before."+u.path,same(o[k],u.before));
    o[k]=u.after;
  }
  const whole=new Map(api.whole_sources.map(s=>[s.module,s]));
  const nodes=new Map(api.current_boundary.nodes.map(n=>[n.module,n]));
  const accepted=new Map(registry.map(n=>[n.module,n]));
  const selected=new Map(selection.subjects.map(n=>[n.module,n]));
  const consumed=new Set(consumption.consumed_source_ids);
  const own=new Map(api.subjects.map(n=>[n.module,n]));
  check("canonical.registry_count",registry.length===1053);
  check("canonical.consumed_count",consumption.count===732&&consumed.size===732);
  check("canonical.selection_count",selection.subjects.length===76);
  check("own.count",api.subjects.length===2);
  check("own.declaration_count",api.own_declarations.length===38);
  check("own.audit_count",api.subjects.reduce((n,s)=>n+s.audits.length,0)===20);
  for(const s of api.subjects){
    check("subject.identity."+s.module,pinOk(s.full_source,s.source));
    const imports=Array.from(s.full_source.matchAll(/^import\s+([^\s]+)$/gm),m=>m[1]);
    const options=Array.from(s.full_source.matchAll(/^set_option\s+.*$/gm),m=>m[0]);
    const audits=Array.from(s.full_source.matchAll(/^#print axioms\s+.*$/gm),m=>m[0]);
    check("subject.imports."+s.module,same(imports,s.imports));
    check("subject.options."+s.module,same(options,s.options));
    check("subject.audits."+s.module,same(audits,s.literal_ordered_audits));
    check("subject.unconsumed."+s.module,!consumed.has(s.source.git_blob));
    check("subject.outside61."+s.module,!selected.has(s.module));
    check("subject.not_adopted."+s.module,!accepted.has(s.module));
    check("subject.no_shortcut."+s.module,!/\bsorry\b|\badmit\b|native_decide|unsafe\s|run_tac|#eval|#reduce/.test(s.full_source));
    check("subject.no_finite_evaluation."+s.module,!/\bdecide\s*\+|fin_cases|interval_cases/.test(s.full_source));
    for(const a of s.audit_records){
      const d=api.own_declarations.find(d=>d.module===s.module&&d.name===a.name);
      check("audit.declaration."+s.module+"."+a.name,!!d&&d.visibility==="public"&&d.kind==="theorem");
      check("audit.name."+s.module+"."+a.name,a.expected_printed_name===d?.qualified_name&&a.qualified_name===d?.qualified_name);
    }
  }
  for(const s of api.whole_sources){
    check("whole.identity."+s.module,pinOk(s.full_source,s.source));
    check("whole.graph_source."+s.module,same(s.source,nodes.get(s.module)?.source));
    check("whole.imports."+s.module,same(Array.from(s.full_source.matchAll(/^import\s+([^\s]+)$/gm),m=>m[1]),s.imports));
    check("whole.graph_imports."+s.module,same(s.imports,nodes.get(s.module)?.imports));
  }
  for(const d of [...api.own_declarations,...api.retained_defining_contracts]){
    const s=whole.get(d.module);
    check("decl.source."+d.module+"."+d.name,!!s&&same(d.source,s.source));
    check("decl.body."+d.module+"."+d.name,!!s&&s.full_source.includes(d.full_declaration));
    check("decl.type_prefix."+d.module+"."+d.name,d.full_declaration.startsWith(d.full_type));
    const id=d.declaration_identity;
    check("decl.identity."+d.module+"."+d.name,pinOk(d.full_declaration,id));
    if(own.has(d.module)){
      check("decl.offset."+d.module+"."+d.name,s.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);
      if(d.kind==="theorem"){
        const m=/\s*:=\s*by\b/.exec(d.full_declaration);
        check("decl.complete_type."+d.name,!!m&&d.full_type===d.full_declaration.slice(0,m.index).trimEnd());
      }
    }
  }
  const decls=new Map(api.retained_defining_contracts.map(d=>[d.module+"|"+d.name,d]));
  for(const d of api.direct_contracts)
    check("direct.exact."+d.module+"."+d.name,same(d,decls.get(d.module+"|"+d.name)));
  for(const a of api.direct_private_helper_bindings){
    check("alias.local."+a.local_alias,api.own_declarations.some(d=>same(d,a.local_declaration)));
    check("alias.binding."+a.local_alias,whole.get(a.binding_module)?.full_source.includes(a.full_binding));
    check("alias.binding_source."+a.local_alias,same(a.binding_source,whole.get(a.binding_module)?.source));
    check("alias.target."+a.local_alias,whole.get(a.target_module)?.full_source.includes(a.target_declaration.full_declaration));
    check("alias.target_source."+a.local_alias,same(a.target_source,whole.get(a.target_module)?.source));
  }
  const expectedEdges=[];
  let acceptedCount=0,selectedCount=0,outsideCount=0;
  for(const n of api.current_boundary.nodes){
    for(const imp of n.imports)expectedEdges.push({from:n.module,to:imp,kind:imp.startsWith("P196.")?"project":"sdk"});
    if(n.status==="ACCEPTED1053_RESTORE_ONLY"){
      acceptedCount++;
      check("graph.accepted.source."+n.module,same(n.source,accepted.get(n.module)?.source));
      check("graph.accepted.imports."+n.module,same(n.imports,accepted.get(n.module)?.imports));
    }else if(selected.has(n.module)){
      selectedCount++;
      check("graph.selected.source."+n.module,same(n.source,selected.get(n.module).source));
      check("graph.selected.imports."+n.module,same(n.imports,selected.get(n.module).imports));
    }else{
      outsideCount++;
      check("graph.outside.source."+n.module,!!whole.get(n.module)&&same(n.source,whole.get(n.module).source));
      check("graph.outside.unconsumed."+n.module,!consumed.has(n.source.git_blob));
    }
  }
  check("graph.edges.exact",same(expectedEdges,api.current_boundary.edges));
  check("graph.counts",acceptedCount===536&&selectedCount===53&&outsideCount===9);
  const positions=new Map(api.current_boundary.topological_modules.map((n,i)=>[n,i]));
  for(const e of expectedEdges){
    check("edge.closed."+e.from+"->"+e.to,e.kind==="sdk"?["Std","Lean"].includes(e.to):nodes.has(e.to));
    check("edge.topological."+e.from+"->"+e.to,e.kind==="sdk"||positions.get(e.to)<positions.get(e.from));
  }
  check("graph.unique_modules",nodes.size===598&&nodes.size===api.current_boundary.nodes.length);
  check("graph.unique_edges",new Set(expectedEdges.map(e=>e.from+"|"+e.to)).size===expectedEdges.length);
  check("graph.no_missing",api.current_boundary.missing.length===0&&api.current_boundary.cycles.length===0);
  for(const d of current.retained_defining_contracts){
    check("retained.parent_exact."+d.module+"."+d.name,same(d,decls.get(d.module+"|"+d.name)));
  }
  const corrected=decls.get("P196.W20ScalarT240.Terminal69FiveFourteenNextThirteenAlgebra|selected_of_equations");
  check("r14.complete_record_type",corrected.full_type.includes("Selected {c71:=c.val")&&corrected.full_type.endsWith("p2:=p2}"));
  check("r14.peer_closed",api.parents.combined.current_metadata_overlay.git_blob==="b91c40dc8fbfa2195d2ec208a5042180935990e0");
  for(let i=0;i<api.subjects.length;i++){
    const s=api.subjects[i],op=inverse.operations[i],rev=inverse.reverse[api.subjects.length-1-i];
    check("inverse.addition."+s.module,op.before===null&&op.after===s.full_source&&same(op.after_identity,s.source));
    check("inverse.reverse."+s.module,rev.after===null&&rev.before===s.full_source&&same(rev.before_identity,s.source));
  }
  const actual=api.subjects[1].full_source;
  const tokens=[
    "have remaining := old.prior.prior","have no9 := remaining.prior.prior.prior",
    "have sixone := root.prior.prior.prior.prior.prior","sixone.prior.prior.incoming",
    "old.thirteen.thirteen_columns five r13","old.fourteen.fourteen_trace five r14",
    "A0cut:=col.early.A0cut,A1cut:=col.early.A1cut",
    "A0cut:=samea0.symm.trans col.a0cut,A1cut:=samea1.symm.trans col.a1cut",
    "link0:=samea0.symm.trans col.link0,link1:=samea1.symm.trans col.link1",
    "have link3 : C.val=(x3+I3.val)/10 := old.incoming.Ccut.trans rec3",
    "have link5 : a5.val=(u5+I5.val)/10 := old.future.acut.trans rec5",
    "Terminal2FifteenFifth.selected_three_inlet a5.val c7.val ten_three",
    "phase3_cut4_zero:=Czero,phase5_cut3_one:=aone",
    "source1:=q1,lcut:=lcut,zvalue:=rfl,xvalue:=rfl,yvalue:=rfl,uvalue:=rfl",
    "forward1:=out1,forward2:=out2,forward3:=out3,forward4:=out4,forward5:=out5",
    "have a0zero : A0.val=0 := seed.link0.trans result.2",
    "Terminal69FiveSeventhNextPhase2.caps_phase57_five_seventeen_four69two_seventh69_five_return_profile"
  ];
  for(let i=0;i<tokens.length;i++)check("actual.same_binding."+i,actual.includes(tokens[i]));
  check("actual.retained105",api.witnesses.prior_original===105&&api.witnesses.original_names.length===105);
  check("actual.same105_type",actual.includes("prior : Terminal69FiveSeventhNextPhase2.OriginalProfile "+api.witnesses.original_application));
  check("actual.conditional_new",actual.includes("columns : (Q rows base 69).getD 6 0=5 →"));
  check("actual.all_public_audits",api.subjects.every(s=>s.audit_records.every(a=>a.visibility==="public")));
  const findings=checks.filter(c=>!c.ok);
  return {schema:"P196_FIVE_SAME_EARLY_RETURN_SIXTH_STATIC_CHECKS_V1",status:findings.length?"FINDINGS":"CLOSED_AUTHOR_TEXT_CHECKS",check_count:checks.length,findings,checks,execution:{lean:false,source:false,certificate:false,provider:false,controller:false,ref:false},qualification:"Own JavaScript compares exact text, identities and metadata only. It does not elaborate or evaluate Lean and is not an independent mathematical peer."};
}
