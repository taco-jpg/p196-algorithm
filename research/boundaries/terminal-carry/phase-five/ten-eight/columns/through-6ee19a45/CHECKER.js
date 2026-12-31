function checkThirdEightPacket(api, context, P) {
  const checks=[],findings=[];
  function check(name,ok,details){const r={name,ok:!!ok};if(details!==undefined)r.details=details;checks.push(r);if(!ok)findings.push(r);}
  const wm=new Map(api.whole_sources.map(s=>[s.module,s])),nm=new Map(api.current_boundary.nodes.map(n=>[n.module,n]));
  const reg=new Map(context.registry.map(s=>[s.module,s])),sel=new Map(context.selection.subjects.map(s=>[s.module,s]));
  const consumed=new Set(context.ledger.consumed_source_ids);
  check("source.only",api.execution.lean_invocations===0&&api.execution.certificate_evaluations===0&&api.execution.provider_replays===0&&api.execution.controller_invocations===0);
  check("authorship.qualified",api.authorship.shared_author_packet&&api.authorship.independent_review==="PENDING_NOT_ASSERTED");
  check("own.count",api.subjects.length===2);
  for(const s of api.whole_sources){
    check("whole.identity."+s.module,P.equal(P.textPin(s.full_source),s.source));
    check("whole.node."+s.module,nm.has(s.module));
    if(nm.has(s.module)){check("whole.node.source."+s.module,P.equal(nm.get(s.module).source,s.source));check("whole.node.imports."+s.module,P.equal(nm.get(s.module).imports,s.imports));}
    check("whole.import.text."+s.module,P.equal(s.imports,[...s.full_source.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1])));
  }
  const declarations=api.own_declarations.concat(api.retained_defining_contracts);
  const dk=new Set();
  for(const d of declarations){
    const k=d.module+"::"+d.qualified_name,s=wm.get(d.module);
    check("declaration.unique."+k,!dk.has(k));dk.add(k);
    check("declaration.source."+k,!!s&&P.equal(s.source,d.source));
    check("declaration.body."+k,!!s&&s.full_source.includes(d.full_declaration));
    check("declaration.hash."+k,P.equal(P.textPin(d.full_declaration),{git_blob:d.declaration_identity.git_blob,bytes:d.declaration_identity.bytes,sha256:d.declaration_identity.sha256}));
    check("declaration.type.prefix."+k,d.full_declaration.startsWith(d.full_type));
    if(d.kind==="theorem"&&d.full_declaration.includes(":= by"))check("declaration.type.complete."+k,d.full_type===d.full_declaration.slice(0,d.full_declaration.indexOf(":= by")).trimEnd());
  }
  for(const s of api.subjects){
    check("own.whole."+s.module,P.equal(s.source,wm.get(s.module)?.source));
    check("own.namespace."+s.module,s.full_source.includes("namespace "+s.namespace+"\n"));
    check("own.options."+s.module,P.equal(s.options,[...s.full_source.matchAll(/^set_option\s+(.+)$/gm)].map(m=>m[0])));
    const lines=[...s.full_source.matchAll(/^#print axioms\s+(\S+)$/gm)].map(m=>m[1]);
    check("audit.literal.order."+s.module,P.equal(lines,s.ordered_audits.map(x=>x.name)));
    check("audit.qualified.order."+s.module,P.equal(s.expected_printed_names,s.ordered_audits.map(x=>x.qualified_name)));
    check("audit.intake.names."+s.module,P.equal(s.audits,s.expected_printed_names));
    for(const a of s.ordered_audits){
      const d=s.declarations.find(d=>d.name===a.name);
      check("audit.declaration."+a.qualified_name,!!d&&d.visibility==="public"&&d.qualified_name===a.qualified_name);
      check("audit.qualification."+a.qualified_name,a.qualified_name===s.namespace+"."+a.name);
    }
    check("own.unconsumed."+s.module,!consumed.has(s.source.git_blob));
    check("own.outside65."+s.module,!sel.has(s.module));
    check("own.no.unsound.placeholder."+s.module,!/\bsorry\b|\badmit\b|\bunsafe\b|native_decide|#eval|by_contra/.test(s.full_source));
  }
  for(const n of api.current_boundary.nodes){
    check("node.import.array."+n.module,Array.isArray(n.imports));
    if(n.status==="ACCEPTED1084_RESTORE_ONLY"){
      check("node.accepted.source."+n.module,reg.has(n.module)&&P.equal(reg.get(n.module).source,n.source));
      check("node.accepted.imports."+n.module,reg.has(n.module)&&P.equal(reg.get(n.module).imports,n.imports));
    } else if(n.status==="SELECTED_NATIVE65_NO_OUTCOME_ASSERTED"){
      check("node.selected.source."+n.module,sel.has(n.module)&&P.equal(sel.get(n.module).source,n.source));
      check("node.selected.imports."+n.module,sel.has(n.module)&&P.equal(sel.get(n.module).imports,n.imports));
      check("node.selected.unconsumed."+n.module,!consumed.has(n.source.git_blob));
    } else {
      check("node.outside.unconsumed."+n.module,!consumed.has(n.source.git_blob));
    }
  }
  const expected=[];
  for(const n of api.current_boundary.nodes)for(const to of n.imports)expected.push({from:n.module,to,kind:nm.has(to)?"project":"sdk"});
  check("edges.exact",P.equal(expected,api.current_boundary.edges));
  for(const e of expected){
    check("edge.source."+e.from+"->"+e.to,nm.has(e.from));
    check("edge.target."+e.from+"->"+e.to,e.kind==="project"?nm.has(e.to):["Std","Lean"].includes(e.to));
  }
  const rank=new Map(api.current_boundary.topological_modules.map((m,i)=>[m,i]));
  for(const e of expected.filter(e=>e.kind==="project"))check("edge.topological."+e.from+"->"+e.to,rank.get(e.to)<rank.get(e.from));
  check("topology.complete",rank.size===nm.size&&api.current_boundary.cycles.length===0&&api.current_boundary.missing.length===0);
  for(const d of api.direct_defining_contracts)check("direct.contract."+d.qualified_name,declarations.some(x=>x.module===d.module&&x.qualified_name===d.qualified_name&&P.equal(x,d)));
  for(const b of api.direct_private_helper_bindings){
    check("private.binding.text."+b.alias,wm.get(b.binding_module).full_source.includes(b.full_binding));
    check("private.local.text."+b.alias,wm.get(b.use_module).full_source.includes(b.local_declaration.full_declaration));
    check("private.target.text."+b.alias,wm.get(b.target_module).full_source.includes(b.target_declaration.full_declaration));
    check("private.target.visibility."+b.alias,b.target_declaration.visibility==="private");
    for(const route of [b.import_route,b.target_import_route])for(let i=0;i+1<route.length;i++)check("private.route."+b.alias+"."+route[i],nm.get(route[i]).imports.includes(route[i+1]));
  }
  for(const b of api.public_alias_bindings)check("public.alias."+b.alias,wm.get(b.target_declaration.module).full_source.includes(b.target_declaration.full_declaration)&&b.target_declaration.visibility==="public");
  for(const o of api.current_source_overlays){
    check("overlay.current."+o.module,P.equal(nm.get(o.module).source,o.current_source));
    check("overlay.retired.consumed."+o.module,consumed.has(o.historical_source.git_blob));
    check("overlay.current.unconsumed."+o.module,!consumed.has(o.current_source.git_blob));
    check("overlay.review."+o.module,!!o.review_authority.independent_peer);
  }
  const act=api.subjects.find(s=>s.role==="ACTUAL").full_source;
  check("caller.original105",api.original_caller.ordered_witnesses.length===105);
  check("caller.prior.whole",act.includes("prior : Terminal69SixSeventhHighLateReturn.OriginalProfile width rows base "+api.original_caller.ordered_witnesses.join(" ")));
  check("caller.early.same",act.includes("old"+".prior".repeat(13)+".fifth"));
  check("caller.return.same",act.includes("old"+".prior".repeat(15)+".incoming"));
  check("caller.future.full16",act.includes("futurecol,history,join75,join76,join77"));
  check("caller.width.internal",act.includes("have hw5 : 5≤width := by have lower := old.prior.width_seven; omega"));
  check("future.accepted.call",act.includes("Terminal11SevenFuture.caps_phase11_17_future_profile width rows hc base hb hw3 n source"));
  check("future.six.accepted.call",act.includes("Terminal11SevenFuture.profile_lower_six 6"));
  check("generic.five.pure.call",act.includes("exact five_impossible ⟨x,Nat.lt_succ_of_le xb⟩ a b c d e gate"));
  check("incoming.same.cuts",act.includes("incoming_fourth_choices x K2 K3 K4 xchoices gate4"));
  check("incoming.same.old.return",act.includes("have model := old.prior.forward2")&&act.includes("have model := old.prior.forward3")&&act.includes("have model := old.prior.forward4"));
  check("audits.count16",api.subjects.reduce((n,s)=>n+s.audits.length,0)===16);
  check("counts.contracts",api.counts.own_declarations===api.own_declarations.length&&api.counts.retained_contracts===api.retained_defining_contracts.length);
  check("counts.modules588",api.current_boundary.nodes.length===588&&api.counts.project_modules===588);
  check("counts.edges1228plus31",expected.filter(e=>e.kind==="project").length===1228&&expected.filter(e=>e.kind==="sdk").length===31);
  check("root.pure.exact",api.subjects[0].full_source===context.root_work.full_source);
  check("partial.inverse.forward",context.partial.slice(0,context.inverse.exact_partial_revision.offset_utf16)+context.inverse.exact_partial_revision.after===act);
  check("partial.inverse.reverse",act.slice(0,context.inverse.exact_partial_revision.offset_utf16)+context.inverse.exact_partial_revision.before===context.partial);
  return {schema:"P196_THIRD8_STATIC_AUTHOR_CHECKS_V1",status:findings.length?"FINDINGS":"PASS_STATIC_ONLY",count:checks.length,findings,checks,source_execution:0,certificate_execution:0,qualification:"Text, source identity, current import/custody, exact caller/alias/API checks only. This is not Lean elaboration or independent review."};
}
