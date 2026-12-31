function checkR14Early(a,b,P){
  const checks=[],C=(name,ok)=>checks.push({name,ok:!!ok}),eq=P.equal;
  const pin=(name,raw,p)=>{const got=P.textPin(raw);for(const k of ["git_blob","bytes","sha256"])C(name+"."+k,got[k]===p[k]);};
  const ws=new Map(),ns=new Map(a.current_boundary.nodes.map(n=>[n.module,n]));
  for(const s of a.whole_sources){C("whole.unique."+s.module,!ws.has(s.module));ws.set(s.module,s);pin("whole."+s.module,s.full_source,s.source);C("whole.node."+s.module,eq(ns.get(s.module)?.source,s.source));C("whole.imports."+s.module,eq(s.imports,[...s.full_source.matchAll(/^import\s+(\S+)$/gm)].map(m=>m[1])));}
  for(const s of a.subjects){
    C("own.whole."+s.module,ws.get(s.module)?.full_source===s.full_source);
    C("own.imports."+s.module,eq(s.imports,[...s.full_source.matchAll(/^import\s+(\S+)$/gm)].map(m=>m[1])));
    C("own.options."+s.module,eq(s.options,s.full_source.split("\n").filter(x=>x.startsWith("set_option "))));
    C("own.no.unproved."+s.module,!/\b(sorry|admit|axiom)\b|#(eval|reduce)|native_decide|\bby_contra\b/.test(s.full_source));
    C("own.audit.order."+s.module,eq(s.audits.map(x=>x.command),s.full_source.split("\n").filter(x=>x.startsWith("#print axioms "))));
    for(const q of s.audits){const d=a.own_declarations.find(d=>d.qualified_name===q.qualified_name);C("audit.public."+q.qualified_name,d?.visibility==="public");}
  }
  const all=[...a.own_declarations,...a.retained_defining_contracts],dm=new Map(),key=d=>(d.visibility==="private"?d.module+"::":"")+d.qualified_name;
  for(const d of all){const w=ws.get(d.module);C("decl.whole."+d.qualified_name,!!w);C("decl.source."+d.qualified_name,eq(w?.source,d.source));C("decl.text."+d.qualified_name,w?.full_source.includes(d.full_declaration));C("decl.type.prefix."+d.qualified_name,d.full_declaration.startsWith(d.full_type));pin("decl."+d.qualified_name,d.full_declaration,d.declaration_identity);if(d.kind==="theorem"){const m=/\s*:=\s*by\b/.exec(d.full_declaration);if(m)C("decl.complete.type."+d.qualified_name,d.full_type===d.full_declaration.slice(0,m.index).trimEnd());}C("decl.unique."+d.qualified_name,!dm.has(key(d)));dm.set(key(d),d);}
  for(const d of a.own_declarations)C("own.offset."+d.qualified_name,ws.get(d.module).full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);
  for(const d of a.direct_contracts)C("direct.exact."+d.qualified_name,eq(d,dm.get(key(d))));
  for(const z of a.direct_private_helper_bindings){C("alias.local."+z.local_alias,eq(z.local_declaration,dm.get(key(z.local_declaration))));C("alias.binding.source."+z.local_alias,eq(ws.get(z.binding_module)?.source,z.binding_source));C("alias.binding."+z.local_alias,ws.get(z.binding_module)?.full_source.includes(z.full_binding));C("alias.target.source."+z.local_alias,eq(ws.get(z.target_module)?.source,z.target_source));C("alias.target.body."+z.local_alias,ws.get(z.target_module)?.full_source.includes(z.target_declaration.full_declaration));C("alias.private."+z.local_alias,z.target_declaration.visibility==="private");}
  pin("selection",b.selection_raw,b.selection_pin);const selection=JSON.parse(b.selection_raw),sm=new Map(selection.subjects.map(s=>[s.module,s]));
  C("selection.71",selection.subjects.length===71);C("selection.1073",selection.counts.accepted_providers===1073);C("selection.756",selection.counts.cumulative_consumed===756);
  const old=new Map(b.parent_nodes.map(n=>[n.module,n])),own=new Set(a.subjects.map(s=>s.module));
  const ix=new Map(a.current_boundary.topological_modules.map((m,i)=>[m,i]));
  for(const n of a.current_boundary.nodes){
    C("node.topological."+n.module,ix.has(n.module));C("node.sdk.not_project."+n.module,!["Lean","Std"].includes(n.module));
    if(own.has(n.module)){C("node.own."+n.module,n.status==="SOURCE_ONLY_OWN_OUTSIDE_NATIVE63");continue;}
    C("node.parent.source."+n.module,eq(n.source,old.get(n.module)?.source));C("node.parent.imports."+n.module,eq(n.imports,old.get(n.module)?.imports));
    if(n.status.startsWith("ACCEPTED")){C("accepted.inherited."+n.module,old.get(n.module)?.status.startsWith("ACCEPTED"));C("accepted.object."+n.module,eq(n.accepted_object,old.get(n.module)?.accepted_object));C("accepted.not.selected."+n.module,!sm.has(n.module));}
    else{const s=sm.get(n.module);C("pending.selected."+n.module,!!s&&n.status==="FROZEN_NATIVE63_SOURCE_OUTCOME_UNASSESSED");C("pending.source."+n.module,eq(n.source,s?.source));C("pending.imports."+n.module,eq(n.imports,s?.imports));C("pending.whole."+n.module,ws.has(n.module));}
  }
  const edges=a.current_boundary.nodes.flatMap(n=>n.imports.map(to=>({from:n.module,to,kind:["Lean","Std"].includes(to)?"sdk":"project"})));
  C("edges.complete",eq(edges,a.current_boundary.edges));for(const e of edges)C("edge.order."+e.from+"->"+e.to,e.kind==="sdk"||ix.get(e.to)<ix.get(e.from));
  const reached=new Set();function walk(m){if(reached.has(m)||["Std","Lean"].includes(m))return;reached.add(m);for(const v of ns.get(m)?.imports||[])walk(v);}a.subjects.forEach(s=>walk(s.module));C("closure.no.extra.nodes",reached.size===ns.size);C("closure.no.missing",a.current_boundary.missing.length===0);C("closure.no.cycles",a.current_boundary.cycles.length===0);
  for(const c of a.metadata_ancestry.retained_type_corrections){const d=all.find(d=>d.module===c.module&&d.qualified_name===c.qualified_name);C("type.overlay.current."+c.qualified_name,d?.full_type===c.after);C("type.overlay.source."+c.qualified_name,eq(d?.source,c.source));C("type.overlay.body."+c.qualified_name,eq(d?.declaration_identity,c.declaration_identity));}
  const pure=a.subjects[0].full_source,actual=a.subjects[1].full_source;
  for(const line of ["(step 69 [12,10,1,2,11,9,5,14,s] a).getD 8 0=ninth70 s a","(step 70 [5,1,3,5,2,9,12,8,s] a).getD 8 0=ninth71 s a","(step 71 [13,6,4,8,7,12,2,11,s] a).getD 8 0=ninth72 s a","(step 72 [7,13,8,16,15,4,6,2,s] a).getD 7 0=eighth73 s a"])C("literal.image."+line,pure.includes(line));
  for(const line of ["tail.c71cut.symm.trans tail.selected.1","tail.e73cut.symm.trans tail.selected.2.1","early.J71cut.trans cut71","early.rvalue.trans fourteen","early.J69cut.symm.trans shape.1","early.source.width_nine","H rows base 73 7=(s73+H rows base 73 8)/10","col.link73.symm.trans col.old73","old.prior.five_eighth_values five","prior:=old,fourteen_excluded:=excluded,selected:=selected"])C("same.actual."+line,actual.includes(line));
  for(const n of [69,70,71,72])C("distinct.fresh.cut"+n,actual.includes("N"+n+".val=H rows base "+n+" 9"));
  C("no.finite73",!actual.includes("N73 : Fin 2")&&!actual.includes("∃ N73"));
  C("original105",a.original_caller.witness_count===105&&a.original_caller.witness_names.length===105&&new Set(a.original_caller.witness_names).size===105);
  const args="width rows base "+a.original_caller.witness_names.join(" ");
  C("prior.same105",actual.includes("prior : Terminal69FiveFourteenNextThirteen.OriginalProfile "+args));
  C("current.only.parents",a.subjects[1].imports.length===2&&a.subjects[1].imports[1]==="P196.W20ScalarT240.Terminal69FiveFourteenNextThirteenActual");
  for(const s of b.inverse.operations){const current=a.subjects.find(x=>x.module.replaceAll(".","/")+".lean"===s.path);C("addition.after."+s.path,current?.full_source===s.full_after&&eq(current?.source,s.after));C("addition.reverse."+s.path,s.reverse.operation==="REMOVE_EXACT_NEW_SOURCE"&&eq(s.reverse.expected,s.after));}
  const h=b.inverse.staged_actual,prefix=h.full_before.slice(0,h.full_before.length-h.before_suffix.length);
  C("partial.actual.prefix",h.full_after===prefix+h.after_suffix&&h.full_before===prefix+h.before_suffix);C("partial.actual.current",h.full_after===actual);pin("partial.actual.before",h.full_before,h.before);pin("partial.pure.before",b.inverse.staged_pure.full_before,b.inverse.staged_pure.before);C("partial.pure.current",b.inverse.staged_pure.full_after===pure);
  C("count.29decl",a.own_declarations.length===29);C("count.17audits",a.subjects.reduce((n,s)=>n+s.audits.length,0)===17);
  C("execution.zero",Object.values(a.execution).every(x=>x===0));
  return{schema:"P196_R14_EARLY_CONTRADICTION_AUTHOR_TEXT_CHECKS_V1",status:checks.every(c=>c.ok)?"PASS":"FINDINGS",counts:{checks:checks.length,failed:checks.filter(c=>!c.ok).length},checks,execution:a.execution};
}
