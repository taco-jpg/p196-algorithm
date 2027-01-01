function reviewContactCastPair(items,graph,adoption,table,H,supplierReads,stdRaw){
 const checks=[];const eq=(label,x,y)=>checks.push({label,ok:H.equal(x,y)});const ok=(label,x)=>checks.push({label,ok:!!x});
 const pin=x=>x&&({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
 const byModule=new Map(graph.modules.map(x=>[x.module,x])),qualified=new Map(table.providers.map(x=>[x.module,x]));
 for(const {name,api:a,old:o,oldPeer,source,driver,inverse:iv} of items){
  const tag=name+" ";
  eq(tag+"complete source bytes",a.whole_source_utf8,source);
  eq(tag+"source pin",H.textPin(source),pin(a.subject.source));
  eq(tag+"prior source pin",H.textPin(iv.before_utf8),pin(iv.before));
  eq(tag+"prior whole API source",iv.before_utf8,o.whole_source_utf8);
  eq(tag+"inverse current source",iv.after_utf8,source);
  eq(tag+"two exact local regions",iv.regions.length,2);
  let reconstructed=iv.before_utf8;
  for(const [j,r] of iv.regions.entries()){
   eq(tag+"exact sequential before "+j,reconstructed.slice(r.start_utf16,r.start_utf16+r.before.length),r.before);
   reconstructed=reconstructed.slice(0,r.start_utf16)+r.after+reconstructed.slice(r.start_utf16+r.before.length);
  }
  eq(tag+"complete forward reconstruction",reconstructed,source);
  let reverse=source;
  for(const [j,r] of [...iv.regions.entries()].reverse()){
   eq(tag+"exact sequential after "+j,reverse.slice(r.start_utf16,r.start_utf16+r.after.length),r.after);
   reverse=reverse.slice(0,r.start_utf16)+r.before+reverse.slice(r.start_utf16+r.after.length);
  }
  eq(tag+"complete inverse reconstruction",reverse,iv.before_utf8);
  eq(tag+"endpoint natural transport",iv.regions[0].after,"    unfold actualStock\n    exact ⟨Int.ofNat_le.mpr hPositive,Int.ofNat_le.mpr hSmall⟩");
  ok(tag+"phase natural transport",iv.regions[1].after.endsWith("    unfold actualStock\n    exact Int.ofNat_le.mpr hPhaseLower"));
  const dt=a.complete_public_type_driver.whole_utf8??a.complete_public_type_driver.text;
  const od=o.complete_public_type_driver.whole_utf8??o.complete_public_type_driver.text;
  eq(tag+"whole imported driver unchanged",dt,od);eq(tag+"actual driver bytes",dt,driver);
  eq(tag+"driver pin",H.textPin(driver),pin(a.subject.driver));
  const peerSubject=oldPeer.data.subject??oldPeer.data.subjects[1];
  ok(tag+"prior distinct peer closed",oldPeer.data.status.startsWith("CLOSED"));
  eq(tag+"prior exact source peer",pin(peerSubject.source),pin(iv.before));
  eq(tag+"prior exact driver peer",pin(peerSubject.driver),pin(a.subject.driver));
  eq(tag+"complete declaration count",a.own_declarations.length,o.own_declarations.length);
  for(let j=0;j<a.own_declarations.length;j++){
   const d=a.own_declarations[j],odc=o.own_declarations[j],nm=tag+d.qualified_name+" ";
   eq(nm+"ordered declaration",d.qualified_name,odc.qualified_name);
   eq(nm+"full header unchanged",d.full_header,odc.full_header);
   eq(nm+"full type unchanged",d.full_type,odc.full_type);
   eq(nm+"whole declaration extent",source.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);
   eq(nm+"source binding",pin(d.source),pin(a.subject.source));
   eq(nm+"header identity",H.textPin(d.full_header),pin(d.header_identity));
   eq(nm+"whole declaration identity",H.textPin(d.full_declaration),pin(d.declaration_identity));
  }
  eq(tag+"public type count",a.public_types.length,o.public_types.length);
  for(let j=0;j<a.public_types.length;j++){
   const t=a.public_types[j],ot=o.public_types[j],nm=tag+"public"+j+" ";
   eq(nm+"full source header",t.full_header??t.complete_source_header,ot.full_header??ot.complete_source_header);
   eq(nm+"full source type",t.full_type??t.complete_source_type,ot.full_type??ot.complete_source_type);
   eq(nm+"complete imported example",t.full_imported_example??t.complete_imported_example,ot.full_imported_example??ot.complete_imported_example);
   eq(nm+"source binding",pin(t.source),pin(a.subject.source));eq(nm+"driver binding",pin(t.driver),pin(a.subject.driver));
  }
  eq(tag+"ordered audits unchanged",a.ordered_audits.map(x=>typeof x==="string"?x:x.qualified_name),o.ordered_audits.map(x=>typeof x==="string"?x:x.qualified_name));
  eq(tag+"source imports unchanged",[...source.matchAll(/^import .+$/gm)].map(x=>x[0]),[...iv.before_utf8.matchAll(/^import .+$/gm)].map(x=>x[0]));
  const oldContracts=o.direct_defining_contracts.contracts??items.find(x=>x.name===name).oldContracts,contracts=a.direct_defining_contracts.contracts;
  eq(tag+"contract count",contracts.length,oldContracts.length);
  for(const c of contracts){
   const oc=oldContracts.find(x=>x.qualified_name===c.qualified_name),nm=tag+"contract "+c.qualified_name+" ";
   ok(nm+"existing closed contract",!!oc);if(!oc)continue;
   eq(nm+"whole header unchanged",c.full_header,oc.full_header);const supplier=supplierReads.find(x=>x.module===c.module);ok(nm+"whole supplier read",!!supplier);if(supplier){eq(nm+"full body current supplier extent",supplier.raw.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);eq(nm+"full current supplier identity",pin(supplier.pin),pin(c.source));}
   eq(nm+"current source owner",pin(c.source),pin(byModule.get(c.module)?.source));
   eq(nm+"header identity",H.textPin(c.full_header),pin(c.header_identity));eq(nm+"declaration identity",H.textPin(c.full_declaration),pin(c.declaration_identity));
  }
  const cl=a.complete_source_closure,ordered=new Set(cl.standard_imports.map(x=>typeof x==="string"?x:x.import));
  for(const m of cl.modules){
   const gm=byModule.get(m.module),qm=qualified.get(m.module),nm=tag+"closure "+m.module+" ";
   ok(nm+"current global owner",!!gm);eq(nm+"source",pin(m.source),pin(gm?.source));eq(nm+"imports",m.imports,gm?.imports);
   if(qm)eq(nm+"qualified object",pin(m.object),pin(qm.object));else eq(nm+"uncompiled object absent",m.object==null,true);
  }
  for(const module of cl.topological_order){
   const m=cl.modules.find(x=>x.module===module);ok(tag+"topological "+module,!!m&&m.imports.every(x=>ordered.has(x)));ordered.add(module);
  }
  eq(tag+"subcone count",cl.modules.length,a.counts.modules);eq(tag+"unique subcone",new Set(cl.modules.map(x=>x.module)).size,cl.modules.length);
  function walk(x,path=[]){
   if(Array.isArray(x)){x.forEach((v,i)=>walk(v,[...path,i]));return;}
   if(!x||typeof x!=="object")return;
   if(x.original34_uninvoked){
    const q=x.original34_uninvoked,p=q.path;
    ok(tag+"valid uninvoked locator "+path.join("."),Array.isArray(p)&&p.length===2&&p[0]==="uninvoked"&&Number.isInteger(p[1])&&p[1]>=0&&p[1]<adoption.uninvoked.length);
    const row=adoption.uninvoked[p?.[1]];
    eq(tag+"uninvoked exact historical source "+path.join("."),pin(row?.source),pin(q.source??x.historical_prior_owner?.source??x.source));
    if(x.module)eq(tag+"uninvoked exact module "+path.join("."),row?.module,x.module);
   }
   for(const [k,v] of Object.entries(x))walk(v,[...path,k]);
  }
  walk(a);
  for(const s of a.standard_library_dependencies.contracts){
   eq(tag+"Std complete declaration "+(s.qualified_name??s.declaration),stdRaw.slice(s.source_start_utf16,s.source_end_utf16),s.full_declaration);
   eq(tag+"Std source identity "+(s.qualified_name??s.declaration),H.textPin(stdRaw),pin(s.source));
  }
  for(const t of a.public_types)eq(tag+"complete driver extent "+t.qualified_name,driver.slice(t.driver_start_utf16,t.driver_end_utf16),t.full_imported_example);

  ok(tag+"no unsupported tactic",!/\bby_contra\b/.test(source));
 }
 return{schema:"P196_ROOT_CONTACT_CAST_PAIR_REVIEW_V1",status:checks.every(x=>x.ok)?"CLOSED_CURRENT_SOURCE_DRIVER_API_AND_CLOSURE_NATIVE_PENDING":"FINDINGS_PENDING_AUTHOR_CORRECTION",comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),native_execution:0};
}