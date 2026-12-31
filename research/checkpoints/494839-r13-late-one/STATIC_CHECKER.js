function checkLateOne(a,b,P){
const checks=[],C=(name,ok)=>checks.push({name,ok:!!ok}),eq=P.equal;
const pin=(n,s,p)=>{const q=P.textPin(s);for(const k of ["git_blob","bytes","sha256"])C(n+"."+k,q[k]===p[k]);};
const ws=new Map(),ds=new Map(),ns=new Map(),pos=new Map();
for(const w of a.whole_sources){C("whole.unique."+w.module,!ws.has(w.module));ws.set(w.module,w);pin("whole."+w.module,w.full_source,w.source);C("whole.imports."+w.module,eq(w.imports,w.full_source.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7).trim())));}
for(const w of b.sources)C("parent.whole."+w.module,eq(ws.get(w.module)?.source,w.source)&&eq(ws.get(w.module)?.imports,w.imports));
for(const d of [...a.retained_defining_contracts,...a.own_declarations]){const k=d.module+"::"+d.name;C("decl.unique."+k,!ds.has(k));ds.set(k,d);const w=ws.get(d.module);C("decl.source."+k,eq(w?.source,d.source));C("decl.body."+k,w?.full_source.includes(d.full_declaration));C("decl.type."+k,d.full_declaration.startsWith(d.full_type));pin("decl.pin."+k,d.full_declaration,d.declaration_identity);}
for(const d of b.retained){const q=ds.get(d.module+"::"+d.name);C("parent.decl."+d.module+"::"+d.name,!!q&&eq(q.source,d.source)&&eq(q.declaration_identity,d.declaration_identity)&&q.full_type===d.full_type);}
for(const s of a.subjects){C("own.pin."+s.module,eq(ws.get(s.module)?.source,s.source));C("own.safe."+s.module,!/\b(sorry|admit|axiom)\b|#(eval|reduce)|native_decide|unsafe\s/.test(s.full_source));C("own.audits."+s.module,eq(s.full_source.split("\n").filter(l=>l.startsWith("#print axioms ")),s.literal_ordered_audits));for(const r of s.audit_records){const d=ds.get(s.module+"::"+r.name);C("audit.public."+r.name,!!d&&d.visibility!=="private");C("audit.label."+r.name,r.expected_printed_name===d?.qualified_name&&!r.private);}}
for(const d of a.direct_contracts)C("direct."+d.qualified_name,eq(ds.get(d.module+"::"+d.name),d));
for(const d of a.direct_private_helper_bindings){C("alias.local."+d.local_alias,a.subjects[1].full_source.includes(d.local_declaration.full_declaration));C("alias.binding."+d.local_alias,ws.get(d.binding_module)?.full_source.includes(d.full_binding));C("alias.target."+d.local_alias,ws.get(d.target_module)?.full_source.includes(d.target_declaration.full_declaration));C("alias.pin."+d.local_alias,eq(ws.get(d.target_module)?.source,d.target_source));}
for(const n of a.current_boundary.nodes){C("node.unique."+n.module,!ns.has(n.module));ns.set(n.module,n);pos.set(n.module,a.current_boundary.topological_modules.indexOf(n.module));C("node.topo."+n.module,pos.get(n.module)>=0);}
const es=new Set(a.current_boundary.edges.map(e=>e.from+"|"+e.to+"|"+e.kind));
C("edges.unique",es.size===a.current_boundary.edges.length);
for(const n of ns.values())for(const i of n.imports){const k=i.startsWith("P196.")?"project":"sdk";C("edge."+n.module+"->"+i,es.has(n.module+"|"+i+"|"+k));if(k==="project"){C("edge.node."+n.module+"->"+i,ns.has(i));C("edge.topo."+n.module+"->"+i,pos.get(i)<pos.get(n.module));}else C("edge.sdk."+n.module+"->"+i,a.current_boundary.sdk_modules.includes(i));}
for(const w of a.whole_sources)C("whole.node."+w.module,eq(ns.get(w.module)?.source,w.source)&&eq(ns.get(w.module)?.imports,w.imports));
for(const n of b.current_boundary.nodes)C("parent.node."+n.module,eq(ns.get(n.module)?.source,n.source)&&eq(ns.get(n.module)?.imports,n.imports));
for(const e of b.current_boundary.edges)C("parent.edge."+e.from+"->"+e.to,es.has(e.from+"|"+e.to+"|"+e.kind));
const o=a.own_declarations.find(d=>d.name==="OriginalProfile"),p=a.own_declarations.find(d=>d.name.endsWith("_late_one_profile")),s=a.subjects[1].full_source;
C("caller.full105",o.full_declaration.split(" : Prop where")[0]===b.old_original.full_declaration.split(" : Prop where")[0]);
const tuple=x=>x.match(/obtain ⟨([^⟩]+),old⟩/)[1];C("caller.tuple105",tuple(p.full_declaration)===tuple(b.old_public.full_declaration));
for(const t of ["old.prior.prior.prior.prior.prior.prior.thirteen","flow.nvalue.trans (old.next_sixth_one five thirteen)","prior : Terminal69FiveThirteenNextSixth.OriginalProfile","prior : Terminal69FiveSeventhThirteenReturn.ReturnColumns","columns : ∃ u w s r : Nat, ∃ a b c d : Fin 2","zero76 : J76.val=0"])C("caller.anchor."+t,s.includes(t));
for(const[n,p,d]of[["a",74,8],["b",75,8],["c",76,8],["d",77,7]])C("fresh."+n,s.includes(n+".val=H rows base "+p+" "+d));
for(const[p,d]of[[74,7],[75,7],[76,7],[77,6]])C("old."+p,s.includes("H rows base "+p+" "+d));
C("no.trap.call",!s.includes("MovingColumnDeadEnds")&&!s.includes("MovingColumnTrap."));
const vals={own_sources:a.subjects.length,own_source_bytes:a.subjects.reduce((n,s)=>n+s.source.bytes,0),own_declarations:a.own_declarations.length,ordered_audits:a.subjects.reduce((n,s)=>n+s.audit_records.length,0),whole_sources:ws.size,retained_contracts:a.retained_defining_contracts.length,inclusive_contracts:ds.size,direct_contracts:a.direct_contracts.length,direct_private_bindings:a.direct_private_helper_bindings.length,recursive_modules:ns.size,project_import_edges:a.current_boundary.edges.filter(e=>e.kind==="project").length,sdk_import_edges:a.current_boundary.edges.filter(e=>e.kind==="sdk").length};
for(const[k,v]of Object.entries(vals))C("count."+k,a.counts[k]===v);
const st={};for(const n of ns.values())st[n.status]=(st[n.status]||0)+1;C("count.status",eq(st,a.counts.status_counts));C("execution.zero",Object.values(a.execution).every(x=>x===0));
return{schema:"P196_R13_LATE_ONE_AUTHOR_STATIC_CHECKS_V1",status:checks.every(c=>c.ok)?"PASS":"FINDINGS",counts:{checks:checks.length,failed:checks.filter(c=>!c.ok).length},checks,execution:a.execution};
}
