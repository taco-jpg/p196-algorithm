function review(I,H){
 const C=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ck=(label,ok)=>C.push({label,ok:!!ok});
 ck("whole source",eq(H(I.source),I.api.source));ck("whole audit",eq(H(I.audit),I.api.audit));
 const es=[...I.source.matchAll(/^theorem\s+(\w+)([\s\S]*?) := by/gm)];
 ck("all4 public endpoints",es.length===4&&I.api.public_endpoints.length===4);
 for(const e of I.api.public_endpoints){ck(e.short_name+" full raw type",es.some(x=>x[1]===e.short_name&&x[2]===e.raw_type));ck(e.short_name+" declaration",I.source.includes(e.declaration+" := by"));ck(e.short_name+" audit type",I.audit.includes("example"+e.raw_type+" := by"));ck(e.short_name+" full caller",I.audit.includes("exact "+e.name+" "+e.argument_order.join(" ")));ck(e.short_name+" raw pin",eq(H(e.raw_type),e.raw_type_pin));}
 ck("23 callers",I.api.public_endpoints.reduce((n,e)=>n+e.argument_order.length,0)===23);
 for(const d of I.api.definitions){ck(d.name+" complete source",I.source.includes(d.complete_definition));ck(d.name+" full pin",eq(H(d.complete_definition),d.pin));const body=d.complete_definition.split(" :=\n")[1];ck(d.name+" complete rfl audit",body&&I.audit.includes(body+" := by\n  rfl"));}
 for(const d of I.api.inherited_definitions){ck(d.name+" original literal",I.r_source.includes(d.complete_definition));ck(d.name+" original pin",eq(H(d.complete_definition),d.pin));const body=d.complete_definition.split(" :=\n")[1]||d.complete_definition.split(" := ")[1];ck(d.name+" whole imported predicate",I.audit.includes(body+" := by\n  rfl"));}
 for(const u of I.api.complete_used_contracts){const src=u.module.endsWith(".ElevenSevenThirteenFourthSelection")?I.m271_source:I.r_source;ck(u.module+" full source",eq(H(src),u.source));const d=u.contract.full_declaration||("theorem "+u.contract.short_name+u.contract.raw_type);ck(u.module+" whole used declaration",src.includes(d+" := by"));}
 for(const d of I.api.inherited_actual_predicates){const body=d.full||d.body;ck(d.module+" inherited relation literal",(d.full?I.previous_source:I.same_ng_source).includes(body));const rhs=body.split(" :=\n")[1];ck(d.module+" inherited relation full audit",I.audit.includes(rhs+" := by\n  rfl"));}
 const original=I.api.inherited_definitions.find(x=>x.name==="SelectedHistory").complete_definition;
 const selected=I.api.definitions[0].complete_definition;
 ck("only A disjunct eliminated",selected===original.replace("def SelectedHistory","def BSelectedHistory").replace("(AHistory (t-1-1) W u f ∨ BHistory (t-1-1) W u f)","BHistory (t-1-1) W u f"));
 ck("same h/K actual caller",I.source.includes("(t-1-1) K (9+5*r) h (by omega) rowH.1 short"));
 ck("original SelectedHistory retained",I.source.includes("refine ⟨history,?_⟩"));
 const bm=new Map(I.accepted_basis.map(x=>[x.module,x]));
 for(const r of I.closure.accepted_providers){const b=bm.get(r.module);ck("accepted original pair "+r.module,b&&eq(r.source,b.source)&&eq(r.object,b.object)&&eq(r.imports,b.imports));}
 ck("145+2 closure",I.closure.accepted_count===145&&I.closure.pending_count===2);
 ck("no holes",I.closure.graph.holes.length===0);ck("no cycles",I.closure.graph.cycles.length===0);
 return{checks:C,passed:C.filter(x=>x.ok).length,failed:C.filter(x=>!x.ok)};
}
