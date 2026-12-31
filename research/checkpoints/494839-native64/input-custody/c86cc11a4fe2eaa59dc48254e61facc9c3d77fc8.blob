function reviewP17(a,registry,consumption,pins,H,parse){
 const checks=[],findings=[],eq=H.equal;
 const peq=(x,y)=>!!x&&!!y&&x.git_blob===y.git_blob&&x.bytes===y.bytes&&x.sha256===y.sha256;
 function ck(name,ok){const r={name,pass:!!ok};checks.push(r);if(!ok)findings.push(r);}
 const sources=new Map(a.whole_sources.map(s=>[s.module,s]));
 const reg=new Map(registry.map(s=>[s.module,s]));
 const own=new Set(a.subjects.map(s=>s.module)),consumed=new Set(consumption.consumed_source_ids);
 ck("two own subjects",a.subjects.length===2);ck("38 full bodies",sources.size===38);
 for(const s of a.whole_sources){ck("source identity "+s.module,peq(H.textPin(s.full_source),s.source));ck("source imports "+s.module,eq([...s.full_source.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]),s.imports));}
 for(const s of a.subjects){
  ck("own whole body "+s.module,sources.get(s.module)?.full_source===s.full_source&&peq(sources.get(s.module)?.source,s.source));
  ck("own unconsumed "+s.module,!consumed.has(s.source.git_blob)&&!reg.has(s.module));
  ck("no proof escape "+s.module,!/\b(sorry|admit|sorryAx|native_decide|unsafe)\b|^\s*axiom\s/m.test(s.full_source));
  const names=[...s.full_source.matchAll(/^#print axioms ([^\n]+)$/gm)].map(m=>"#print axioms "+m[1]);
  ck("ordered audits "+s.module,eq(names,s.audits));
 }
 for(const [kind,ds] of [["own",a.own_declarations],["retained",a.retained_defining_contracts],["selected",a.selected_defining_contracts]])for(const d of ds){
  const s=sources.get(d.module),key=kind+" "+d.module+" "+d.name;
  ck("declaration source "+key,peq(s?.source,d.source));
  ck("declaration embedding "+key,!!s&&s.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);
  ck("declaration identity "+key,peq(H.textPin(d.full_declaration),d.declaration_identity));
  ck("declaration complete header "+key,d.full_declaration.startsWith(d.full_type));
 }
 ck("45 own declarations",a.own_declarations.length===45);
 ck("28 ordered audit targets",a.subjects.reduce((n,s)=>n+s.audits.length,0)===28);
 const graph=new Map(a.current_boundary.nodes.map(n=>[n.module,n]));
 const visited=new Set(),active=new Set(),edges=[],cycles=[],missing=[];
 function visit(m){if(active.has(m)){cycles.push(m);return;}if(visited.has(m))return;const n=graph.get(m);if(!n){missing.push(m);return;}visited.add(m);active.add(m);for(const d of n.imports){edges.push([m,d]);if(d.startsWith("P196."))visit(d);}active.delete(m);}
 for(const s of a.subjects)visit(s.module);
 ck("complete573 module closure",visited.size===573&&missing.length===0&&cycles.length===0);
 ck("1195 project edges",edges.filter(e=>e[1].startsWith("P196.")).length===1195);
 ck("31 SDK edges",edges.filter(e=>!e[1].startsWith("P196.")).length===31);
 let accepted=0;
 for(const n of graph.values())if(reg.has(n.module)){accepted++;ck("accepted graph identity "+n.module,peq(n.source,reg.get(n.module).source)&&eq(n.imports,reg.get(n.module).imports));}
 ck("529 accepted modules",accepted===529);
 ck("current registry binding",peq(a.current_boundary.registry,pins.registry));
 ck("current consumption binding",peq(a.current_boundary.consumption,pins.consumption));
 for(const b of a.direct_private_helper_bindings){
  const key=b.local_alias;
  ck("local alias "+key,sources.get(b.use_module)?.full_source.includes(b.local_declaration.full_declaration)&&peq(sources.get(b.use_module)?.source,b.use_source));
  ck("whole elaborator "+key,sources.get(b.binding_module)?.full_source.includes(b.full_binding)&&peq(sources.get(b.binding_module)?.source,b.binding_source));
  ck("whole private target "+key,sources.get(b.target_module)?.full_source.includes(b.target_declaration.full_declaration)&&peq(sources.get(b.target_module)?.source,b.target_source));
  for(const route of [b.import_route,b.target_import_route])for(let i=0;i+1<route.length;i++)ck("alias route "+key+" "+route[i],graph.get(route[i])?.imports.includes(route[i+1]));
 }
 ck("four exact aliases",a.direct_private_helper_bindings.length===4);
 for(const b of a.fresh_repair_bindings){ck("fresh repair current node "+b.original59_index,peq(graph.get(b.module)?.source,b.current_source));ck("fresh repair current whole body "+b.original59_index,peq(sources.get(b.module)?.source,b.current_source));ck("old rejected consumed "+b.original59_index,consumed.has(b.historical_source.git_blob));ck("fresh repair unconsumed "+b.original59_index,!consumed.has(b.current_source.git_blob));}
 for(const f of a.whole_addition_body.files){ck("addition empty predecessor "+f.module,f.before.text===""&&f.before.kind==="ABSENT_FILE");ck("addition exact whole body "+f.module,f.after.text===sources.get(f.module)?.full_source&&peq(H.textPin(f.after.text),f.after.source));}
 const w=a.whole_addition_body.wip_pure_progression,o=w.operation;
 ck("WIP original identity",peq(H.textPin(w.historical_full_source),w.historical_source));
 ck("WIP current identity",peq(H.textPin(w.current_full_source),w.current_source));
 ck("WIP forward exact",w.historical_full_source.slice(o.offset_utf16,o.offset_utf16+o.before.length)===o.before&&w.historical_full_source.slice(0,o.offset_utf16)+o.after+w.historical_full_source.slice(o.offset_utf16+o.before.length)===w.current_full_source);
 ck("WIP inverse exact",w.current_full_source.slice(o.offset_utf16,o.offset_utf16+o.after.length)===o.after&&w.current_full_source.slice(0,o.offset_utf16)+o.before+w.current_full_source.slice(o.offset_utf16+o.after.length)===w.historical_full_source);
 const module=a.subjects[0].module,oldDecls=parse(module,w.historical_source,w.historical_full_source,H),newDecls=parse(module,w.current_source,w.current_full_source,H),dm=new Map(newDecls.map(d=>[d.name,d]));
 ck("27 old declarations retained",oldDecls.length===27&&newDecls.length===30);
 for(const d of oldDecls)ck("WIP body unchanged "+d.name,dm.get(d.name)?.full_declaration===d.full_declaration);
 ck("105 witnesses retained literally",a.witnesses.prior.length===105&&eq(a.witnesses.prior,a.witnesses.current));
 ck("original caller literal",a.caller.unchanged_assumptions===a.caller.previous_unchanged_assumptions);
 return{schema:"P196_ROOT_P17_INDEPENDENT_CHECKS_V1",checks,check_count:checks.length,findings,counts:{subjects:2,source_bodies:38,own_declarations:45,audits:28,project_modules:visited.size,accepted_modules:accepted,edges:edges.length}};
}
