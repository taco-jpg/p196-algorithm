function checkActualFirstReserveLoss(x,H) {
const checks=[],ck=(label,pass)=>checks.push({label,pass:!!pass});
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pin=p=>p==null?null:{git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256};
const same=(a,b)=>eq(pin(a),pin(b)),norm=s=>s.replace(/\s+/g," ").trim();
const a=x.api,src=x.source,drv=x.driver;
ck("source bytes",same(H.textPin(src),a.subject.source));
ck("driver bytes",same(H.textPin(drv),a.subject.driver));
ck("three declarations/examples/audits",a.own_declarations.length===3&&a.public_types.length===3&&a.ordered_audits.length===3);
ck("source declaration count",[...src.matchAll(/^theorem /gm)].length===3);
ck("no duplicate horizon or short-coordinate definition",!/^.*(?:def reserveLossHorizon|theorem realizes_one_not_three_has_short_coordinate)/m.test(src));
ck("source/API literal",src===a.whole_source_utf8);
ck("driver/API literal",drv===a.complete_public_type_driver.whole_utf8);
for(const d of a.own_declarations){
 ck(d.name+" source span",src.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
 ck(d.name+" header span",src.slice(d.source_header_start_utf16,d.source_header_end_utf16)===d.full_header);
 ck(d.name+" declaration hash",same(H.textPin(d.full_declaration),d.declaration_identity));
 ck(d.name+" header hash",same(H.textPin(d.full_header),d.header_identity));
 ck(d.name+" actual premise",d.full_header.includes("(hc : ActualProfile q L threshold c)"));
 ck(d.name+" removed old premises",!/\bB\b|\bhLow\b|\bGreatestActual\b/.test(d.full_header));
 ck(d.name+" positive full return",d.full_header.includes("(hp : 0<p)")&&d.full_header.includes("(hReturn : iterate profileSuccessor p c=c)"));
 ck(d.name+" supplied n",/\(n(?: i)? : Nat\)/.test(d.full_header)&&!d.full_declaration.includes("obtain ⟨n"));
}
for(const t of a.public_types){
 const d=a.own_declarations[t.index],ex=t.full_imported_example;
 ck(t.name+" type owner",d.qualified_name===t.qualified_name&&d.full_header===t.full_header&&d.full_type===t.full_type);
 ck(t.name+" example full span",drv.slice(t.driver_start_utf16,t.driver_end_utf16)===ex);
 ck(t.name+" example hash",same(H.textPin(ex),t.example_identity));
 ck(t.name+" exact full type",norm(t.full_header.replace(/^theorem\s+\S+/,""))===norm(ex.slice(7,ex.lastIndexOf(":="))));
 ck(t.name+" arguments",ex.endsWith("@"+t.qualified_name+" "+t.explicit_arguments.join(" ")));
 ck(t.name+" current source/driver",same(t.source,a.subject.source)&&same(t.driver,a.subject.driver));
}
const aud=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(r=>r[1]);
ck("source audit order",eq(aud(src).map(n=>a.subject.namespace+"."+n),a.ordered_audits));
ck("driver audit order",eq(aud(drv),a.ordered_audits));
for(const [i,s] of [src,drv].entries())ck("whole addition "+i,x.inverse.files[i].before_utf8===""&&x.inverse.files[i].after_utf8===s);
ck("prior sources unmodified",x.inverse.existing_sources_modified===false&&x.reuse.existing_sources_modified===false);
for(const r of x.reuse.adaptations){
 ck(r.current_name+" complete donor slice",x.oldSource.slice(...r.donor_span)===r.before_utf8);
 let s=r.before_utf8;
 for(const [i,o] of r.sequential_operations.entries()){
  ck(r.current_name+" forward site "+i,s.slice(o.offset_utf16,o.offset_utf16+o.before.length)===o.before);
  s=s.slice(0,o.offset_utf16)+o.after+s.slice(o.offset_utf16+o.before.length);
 }
 ck(r.current_name+" whole forward",s===r.after_utf8);
 for(const [i,o] of r.sequential_operations.slice().reverse().entries()){
  ck(r.current_name+" reverse site "+i,s.slice(o.offset_utf16,o.offset_utf16+o.after.length)===o.after);
  s=s.slice(0,o.offset_utf16)+o.before+s.slice(o.offset_utf16+o.after.length);
 }
 ck(r.current_name+" whole reverse",s===r.before_utf8);
 ck(r.current_name+" current exact declaration",a.own_declarations.find(d=>d.name===r.current_name).full_declaration===r.after_utf8);
}
ck("17 declared transformations",x.reuse.adaptations.reduce((n,r)=>n+r.sequential_operations.length,0)===17);

ck("27 complete contracts",a.direct_defining_contracts.contracts.length===27);
ck("17 whole project suppliers",x.suppliers.length===17);
for(const s of x.suppliers)ck(s.module+" whole source identity",same(H.textPin(s.raw),s.pin));
for(const d of a.direct_defining_contracts.contracts){
 const s=x.suppliers.find(r=>r.module===d.module);
 ck(d.qualified_name+" source owner",!!s&&same(s.pin,d.source));
 ck(d.qualified_name+" complete declaration",!!s&&s.raw.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
 ck(d.qualified_name+" declaration hash",same(H.textPin(d.full_declaration),d.declaration_identity));
 ck(d.qualified_name+" complete header",d.full_declaration.startsWith(d.full_header)&&same(H.textPin(d.full_header),d.header_identity));
}
const std=a.standard_library_dependencies;
ck("exact SDK4.19 multiplication source",same(H.textPin(x.stdSource),std.source));
ck("exact SDK multiplication declaration",x.stdSource.slice(std.source_start_utf16,std.source_end_utf16)===std.full_declaration);
ck("public existing horizon exact",a.direct_defining_contracts.contracts.find(d=>d.name==="reserveLossHorizon").full_declaration.includes("p*((actualStock q L c n 0 i).toNat+1)"));
const body0=a.own_declarations[0].full_declaration;
ck("actual supplied window supplier",body0.includes("actual_supplied_window_stock_phases q L threshold ha\n    c hc p hp hReturn n (p*k)"));
const body1=a.own_declarations[1].full_declaration;
ck("existing original step K1",body1.includes("original_realizes_step_with_reserve q L threshold ha\n    (iterate profileSuccessor j c) 1 (n+j)"));
ck("public short-coordinate supplier",body1.includes("realizes_one_not_three_has_short_coordinate q L threshold"));
const body2=a.own_declarations[2].full_declaration;
ck("actual supplied tail supplier",body2.includes("actual_supplied_nondepleting_tail q L threshold\n      ha c hc p hp hReturn hSigns n hStart"));
ck("dichotomy explicit sign split",body2.includes("by_cases hSigns : ∀ i : Nat, 0≤cycleStockShift c p i"));
const mods=a.complete_source_closure.modules,order=new Map(mods.map((r,i)=>[r.module,i]));
ck("72/54/17/own closure",mods.length===72&&mods.filter(r=>r.object).length===54&&mods.filter(r=>!r.object).length===18);
for(const r of mods){
 if(r.module===a.subject.module)ck("own closure source",same(r.source,a.subject.source));
 else if(r.module===x.tailAPI.subject.module)ck("tail parent exact",same(r.source,x.tailAPI.subject.source)&&r.object===null);
 else {
  const g=x.graph.modules.find(g=>g.module===r.module);
  ck(r.module+" graph source",!!g&&same(g.source,r.source));
  ck(r.module+" graph imports",!!g&&eq(g.imports,r.imports));
  ck(r.module+" graph object",!!g&&same(g.object,r.object));
 }
 for(const dep of r.imports)if(dep.startsWith("P196."))ck(r.module+" dependency "+dep,order.has(dep)&&order.get(dep)<order.get(r.module));
 if(r.object){
  const q=x.qualified.providers.find(q=>q.module===r.module);
  ck(r.module+" qualified source/object",!!q&&same(q.source,r.source)&&same(q.object,r.object));
  ck(r.module+" unchanged qualified scope",r.status==="EXISTING_QUALIFIED_PROVIDER_SCOPE_UNCHANGED");
 }
}
ck("prior object bytes unchanged",mods.reduce((n,r)=>n+(r.object?.bytes||0),0)===37465576);
ck("source absent from consumed955",x.context.count===955&&!x.context.excluded_source_ids.includes(a.subject.source.git_blob));
ck("original33 zero admissions preserved",x.adoption.source_and_type_admissions.length===0&&x.adoption.original_pool_unchanged===true);
ck("old public lemma parent retained",a.current_parent_bindings[1].API.git_blob===x.oldAPIPin.git_blob);
ck("actual tail full peer retained",a.current_parent_bindings[0].distinct_peer.git_blob===x.tailPeerPin.git_blob);
const code=src.replace(/\/-[\s\S]*?-\//g," ").replace(/--[^\n]*/g," ");
ck("no proof bypass tokens",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(code));
ck("zero source/native/endpoint actions",["source","driver","provider","compiler","native","original_endpoint","archive","refs"].every(k=>a.execution[k]===0));
return {schema:"P196_ACTUAL_FIRST_RESERVE_LOSS_STATIC_CHECKS_V1",comparisons:checks.length,findings:checks.filter(c=>!c.pass),checks};
}
