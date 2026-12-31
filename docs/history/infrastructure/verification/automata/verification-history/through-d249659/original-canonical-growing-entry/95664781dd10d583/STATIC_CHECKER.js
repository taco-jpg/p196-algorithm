function checkCanonical(x,H){
 const {api:a,source,driver,inverse,base,basePin,decls,examples,known,evenPeer}=x,rows=[];
 const ck=(name,ok,detail)=>rows.push({name,ok:!!ok,...(ok?{}:{detail})});
 const eq=(name,p,q)=>ck(name,H.equal(p,q),{actual:p,expected:q});
 const unit=a.subject, units=[...base.modules,...a.complete_source_closure.additional_whole_modules,unit];
 const by=new Map(units.map(u=>[u.module,u]));
 eq("source.pin",H.textPin(source),unit.source);eq("source.literal",source,unit.source_text);
 eq("driver.pin",H.textPin(driver),a.public_type_audit.source);eq("driver.literal",driver,a.public_type_audit.source_text);
 eq("base.pin",basePin,a.complete_source_closure.base_container);
 eq("inverse.after.source",inverse.after.source,unit.source);eq("inverse.after.text",inverse.after.source_text,source);
 eq("inverse.before.absent",inverse.before.absent,true);eq("inverse.forward.count",inverse.forward.length,1);eq("inverse.reverse.count",inverse.reverse.length,1);
 eq("inverse.forward.source",inverse.forward[0].source,unit.source);eq("inverse.reverse.module",inverse.reverse[0].module,unit.module);
 eq("own.count",a.own_declarations.length,8);
 eq("own.public",a.own_declarations.filter(d=>d.modifier==="public").length,7);
 eq("own.private",a.own_declarations.filter(d=>d.modifier==="private").length,1);
 eq("direct.count",a.direct_defining_contracts.length,33);
 eq("direct.unique",new Set(a.direct_defining_contracts.map(d=>d.qualified_name)).size,33);
 for(const d of [...a.own_declarations,...a.direct_defining_contracts]){
  const u=by.get(d.module);ck("decl.module."+d.qualified_name,!!u);if(!u)continue;
  eq("decl.source."+d.qualified_name,d.source,u.source);
  eq("decl.header.hash."+d.qualified_name,H.textPin(d.full_header),d.header_identity);
  eq("decl.body.hash."+d.qualified_name,H.textPin(d.full_declaration),d.declaration_identity);
  eq("decl.extent."+d.qualified_name,u.source_text.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);
  ck("decl.header.literal."+d.qualified_name,d.full_declaration.startsWith(d.full_header));
 }
 for(const d of decls){
  const other=a.own_declarations.find(x=>x.name===d.name);
  ck("independent.catalog.name."+d.name,!!other);
  if(other){eq("independent.catalog.header."+d.name,other.full_header,d.full_header);eq("independent.catalog.body."+d.name,other.full_declaration.split("\n/--")[0].trim(),d.full_declaration.trim());}
 }
 const pubs=decls.filter(d=>d.modifier==="public");
 eq("driver.examples.count",examples.length,7);
 for(let n=0;n<7;n++){
  eq("driver.type."+n,examples[n].driver_type,pubs[n].full_header.replace(/^(?:def|theorem) \S+/,"example"));
  eq("driver.name."+n,examples[n].qualified_name,pubs[n].qualified_name);
  ck("driver.literal.example."+n,driver.includes(examples[n].driver_type+" :=\n  "+examples[n].application));
 }
 ck("driver.namespace",driver.includes("namespace "+unit.module));ck("driver.noncomputable",driver.includes("noncomputable section"));
 eq("driver.import",[...driver.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),[unit.module]);
 const sourceAudits=[...source.matchAll(/^#print axioms (\S+)$/gm)].map(m=>unit.module+"."+m[1]);
 const driverAudits=[...driver.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
 eq("audits.source.count",sourceAudits.length,5);eq("audits.driver",driverAudits,sourceAudits);
 const apiAudits=a.ordered_audits.map(v=>typeof v==="string"?v:(v.expected_output??v.qualified_name));
 eq("audits.api",apiAudits,sourceAudits);
 eq("audits.public",sourceAudits,pubs.filter(d=>d.kind==="theorem").map(d=>d.qualified_name));
 eq("closure.count",by.size,30);eq("closure.inline.count",a.complete_source_closure.additional_whole_modules.length,4);
 eq("closure.base.count",base.modules.length,25);eq("closure.total",a.complete_source_closure.total_module_count,30);
 const pe=[],se=[];
 for(const u of units){
  eq("whole.hash."+u.module,H.textPin(u.source_text),u.source);
  const imports=[...u.source_text.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
  if(u.imports)eq("whole.imports."+u.module,imports,u.imports);
  for(const im of imports){ck("whole.resolved."+u.module+"."+im,by.has(im)||im==="Std"||im==="Lean");(by.has(im)?pe:se).push([u.module,im]);}
 }
 const sort=e=>e.map(x=>JSON.stringify(x)).sort();
 eq("graph.project",sort(a.graph.project_edges),sort(pe));eq("graph.sdk",sort(a.graph.sdk_edges),sort(se));
 eq("graph.project.count",pe.length,40);eq("graph.sdk.count",se.length,1);
 eq("graph.missing",a.graph.missing,[]);eq("graph.cycles",a.graph.cycles,[]);
 eq("graph.topology.count",a.graph.topological_order.length,30);
 const order=new Map(a.graph.topological_order.map((m,n)=>[m,n]));
 for(const [m,im]of pe)ck("graph.order."+m+"."+im,order.get(im)<order.get(m));
 const km=new Map(known.map(p=>[p.module,p]));
 eq("providers.count",a.current_provider_catalogue.length,27);
 for(const p of a.current_provider_catalogue){
  const kp=km.get(p.module);ck("provider.actual.bound."+p.module,!!kp);if(!kp)continue;
  eq("provider.source."+p.module,p.source,by.get(p.module).source);
  eq("provider.actual.source."+p.module,p.source,kp.source);
  eq("provider.actual.object."+p.module,p.object,kp.object);
 }
 eq("pending.count",a.current_pending_prerequisites.length,2);
 eq("pending.modules",a.current_pending_prerequisites.map(p=>p.module).sort(),["P196.OriginalArithmeticGuard.EvenCollarFamily","P196.OriginalArithmeticGuard.OddNearFullAllParity"].sort());
 for(const p of a.current_pending_prerequisites){
  eq("pending.source."+p.module,p.source,by.get(p.module).source);
  ck("pending.not.accepted."+p.module,!a.current_provider_catalogue.some(q=>q.module===p.module));
 }
 const ep=a.current_pending_prerequisites.find(p=>p.module.endsWith(".EvenCollarFamily"));
 eq("even.peer.source",evenPeer.subject,ep.source);
 eq("even.peer.api",evenPeer.author_api,ep.api);
 eq("even.peer.open",Array.isArray(evenPeer.open_findings)?evenPeer.open_findings.length:evenPeer.open_findings,0);
 ck("own.not.accepted",!a.current_provider_catalogue.some(p=>p.module===unit.module));
 const ds=new Map(decls.map(d=>[d.name,d]));
 ck("canonical.same.coordinates",ds.get("canonicalPredecessor").full_declaration.includes("canonicalSource (nextColumns q L 0) (nextColumns q L m) (m - 2)"));
 ck("even.exact.supplier",ds.get("even_canonical_ready_step").full_declaration.includes("EvenCollarFamily.all_even_stocks_realized a b c n hc hn"));
 ck("odd.exact.supplier",ds.get("odd_canonical_ready_step").full_declaration.includes("GrowingCollarFamily.upper_collar_realized a (c / 2) (n / 2)"));
 ck("middle.same.profile",ds.get("profile_canonical_source").full_declaration.includes("hz.2.2.2.trans p.prior.predecessor.symm"));
 ck("same.old.provenance",ds.get("provenance_canonical_middle").full_header.includes("OddEntryProvenance M v m w ∧"));
 ck("same.double.image",ds.get("provenance_canonical_middle").full_declaration.includes("old.image.trans (congrArg stepWord himage).symm"));
 ck("same.normal.P",ds.get("original_canonical_growing_entry_normal_form").full_declaration.includes("⟨K, P, hcP, hsP, hseedP, hP, hgood, ?_⟩"));
 ck("same.normal.w",ds.get("original_canonical_growing_entry_normal_form").full_declaration.includes("⟨w, old, hparity,"));
 ck("no.canonical.acceptance",!/\baccepts\s+\(?canonical/.test(source));
 ck("no.holes",!/\b(?:sorry|admit|native_decide)\b/.test(source));
 eq("no.execution",[a.source_execution,a.finite_search,a.provider_replay,a.ref_actions],[0,0,0,0]);
 return{schema:"P196_CANONICAL_GROWING_ENTRY_INDEPENDENT_STATIC_CHECKS_V1",comparisons:rows.length,findings:rows.filter(r=>!r.ok),rows,scope:"New Root source/caller plus exact source/type/provider bindings; no parent proof replay or Lean evaluation."};
}