function checkFinite196Search(raw,pins,H){
 const rows=[];const ck=(name,ok)=>rows.push({name,ok:!!ok});
 for(const [name,pin] of Object.entries(pins))ck("input:"+name,H.equal(H.textPin(raw[name]),pin));
 const source=raw.source,driver=raw.driver,d=JSON.parse(raw.declarations),t=JSON.parse(raw.types),
  c=JSON.parse(raw.contracts),cl=JSON.parse(raw.closure),st=JSON.parse(raw.std_contracts),
  result=JSON.parse(raw.result),cfg=JSON.parse(raw.config),actual=JSON.parse(raw.actual77),
  inv=JSON.parse(raw.addition_inverse),parent=JSON.parse(raw.parent_api),peer=JSON.parse(raw.parent_peer);
 ck("source module imports",source.startsWith("import P196.CarrySwitchOriginalFinite196Certificate\n"));
 ck("new source not admitted",!actual.providers.some(x=>x.source.git_blob===pins.source.git_blob));
 ck("parent peer exact source",H.equal(peer.subject.source,parent.subject.source));
 ck("parent peer exact driver",H.equal(peer.subject.driver,parent.subject.driver));
 ck("parent peer exact API",H.equal(peer.subject.API,pins.parent_api));
 ck("parent peer closed",peer.status==="COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING");
 ck("addition before empty",inv.before.source_utf8===""&&inv.before.driver_utf8==="");
 ck("addition source exact",inv.after.source_utf8===source);
 ck("addition driver exact",inv.after.driver_utf8===driver);
 ck("declaration count",d.declarations.length===24&&d.count===24);
 for(const x of d.declarations){
  ck("decl source:"+x.name,H.equal(x.source,pins.source));
  ck("decl extent:"+x.name,source.slice(x.start_utf16,x.end_utf16)===x.complete_declaration);
  ck("decl hash:"+x.name,H.equal(H.textPin(x.complete_declaration),x.declaration_identity));
  ck("header hash:"+x.name,H.equal(H.textPin(x.complete_header),x.header_identity));
  ck("header prefix:"+x.name,x.complete_declaration.startsWith(x.complete_header));
 }
 ck("full type count",t.public_types.length===4);
 for(const x of t.public_types){
  const own=d.declarations.find(y=>y.name===x.name);
  ck("type owner:"+x.name,!!own&&!own.private&&own.kind==="theorem");
  ck("type header:"+x.name,own?.complete_header===x.complete_header);
  ck("type source:"+x.name,H.equal(x.source,pins.source));
  ck("type driver:"+x.name,H.equal(x.driver,pins.driver));
  ck("type example extent:"+x.name,driver.slice(x.driver_start_utf16,x.driver_end_utf16)===x.full_example);
  ck("type example hash:"+x.name,H.equal(H.textPin(x.full_example),x.example_identity));
  ck("type exact imported theorem:"+x.name,x.full_example.includes("exact "+x.qualified_name+" "));
 }
 ck("whole driver",t.whole_driver_utf8===driver);
 const audits=[...driver.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
 ck("ordered audits",H.equal(audits,t.ordered_qualified_audits));
 const wm=new Map(c.whole_suppliers.map(x=>[x.module,x]));
 ck("contract count",c.count===68&&c.contracts.length===68);
 for(const x of c.whole_suppliers)ck("whole supplier:"+x.module,H.equal(H.textPin(x.complete_source_utf8),x.source));
 for(const x of c.contracts){
  const w=wm.get(x.module);
  ck("contract source:"+x.qualified_name,!!w&&H.equal(w.source,x.source));
  ck("contract body:"+x.qualified_name,w?.complete_source_utf8.slice(x.source_start_utf16,x.source_end_utf16)===x.full_declaration);
  ck("contract body hash:"+x.qualified_name,H.equal(H.textPin(x.full_declaration),x.declaration_identity));
  ck("contract header hash:"+x.qualified_name,H.equal(H.textPin(x.full_header),x.header_identity));
 }
 const can=d.declarations.find(x=>x.name==="seed_canonical").complete_declaration;
 const donor=c.contracts.find(x=>x.qualified_name==="DecimalWidthGrowth.canonical196").full_declaration;
 ck("credited seed proof literal",can.slice(can.indexOf(":= by"))===donor.slice(donor.indexOf(":= by")));
 const modules=new Map(cl.modules.map(x=>[x.module,x])),topo=new Map(cl.topological_order.map((x,i)=>[x,i]));
 ck("closure76",cl.modules.length===76&&modules.size===76&&topo.size===76);
 ck("closure109edges",cl.edges.length===109);
 ck("closure71qualified",cl.modules.filter(x=>x.status==="QUALIFIED_ORIGINAL_PROVIDER_EXACT_SCOPE_REUSED").length===71);
 ck("closure own",H.equal(modules.get(cl.root)?.source,pins.source));
 for(const x of cl.modules){
  ck("module topo:"+x.module,topo.has(x.module));
  if(x.status==="QUALIFIED_ORIGINAL_PROVIDER_EXACT_SCOPE_REUSED"){
   const p=actual.providers.find(y=>y.module===x.module);
   ck("qualified source:"+x.module,!!p&&H.equal(p.source,x.source));
   ck("qualified object:"+x.module,!!p&&H.equal(p.object,x.object));
   ck("qualified imports:"+x.module,!!p&&H.equal(p.imports,x.imports));
  }else ck("pending no object:"+x.module,x.object===undefined||x.object===null);
  for(const imported of x.imports.filter(y=>y!=="Std")){
   ck("import exists:"+x.module+"<-"+imported,modules.has(imported));
   ck("import before:"+x.module+"<-"+imported,topo.get(imported)<topo.get(x.module));
  }
 }
 for(const e of cl.edges)ck("edge declared:"+e.from+"<-"+e.to,modules.get(e.from)?.imports.includes(e.to));
 for(const x of st.whole_sources)ck("Std whole:"+x.url,H.equal(H.textPin(x.complete_source_utf8??x.whole_utf8),x.source));
 for(const x of st.contracts){
  const w=st.whole_sources.find(y=>H.equal(y.source,x.source)),text=w?.complete_source_utf8??w?.whole_utf8;
  ck("Std exact body:"+x.qualified_name,text?.slice(x.source_start_utf16,x.source_end_utf16)===x.full_declaration);
 }
 ck("configuration exact",H.equal(result.config,cfg));
 ck("config declared rectangle",cfg.maxN===20000&&cfg.maxP===64);
 ck("result code exact",H.equal(result.code,pins.search_code));
 ck("result config pin exact",H.equal(result.configuration,pins.config));
 ck("finite grid complete",result.status==="COMPLETE_DECLARED_FINITE_GRID");
 ck("pair count",result.stats.testedStartPeriodPairs===(cfg.maxN-11)*cfg.maxP);
 ck("all control mismatches",result.stats.controlMismatch===result.stats.testedStartPeriodPairs&&result.stats.controlMatches===0);
 ck("no masks executed",result.stats.enumeratedMasks===0&&result.controlMatchedPairs.length===0);
 ck("no skips",result.unresolved.length===0&&result.stats.enumerationDeferred===0);
 ck("no certificate",result.witnesses.length===0&&result.stats.certificates===0);
 ck("exact terminal horizon",result.terminal.n===cfg.maxN+cfg.maxP&&result.terminal.fullPairRow.length===8323);
 ck("max run8",result.stats.maxHalfRunLength===8);
 ck("no palindrome observed",result.stats.palindromeTimes.length===0&&result.stats.badTimes.length===0);
 for(const key of ["numericSteps","foldedStepChecks","allFiniteSuccessorChecks","badNextPalindromeChecks"])
  ck("full horizon crosscheck:"+key,result.stats[key]===20064);
 ck("BigInt513",result.stats.bigIntChecks===513);
 ck("period rows64",result.byPeriod.length===64);
 for(const x of result.byPeriod)ck("period grid:"+x.p,x.p>=1&&x.p<=64&&x.pairs===19989&&x.controlMatches===0&&x.masks===0&&x.certificates===0);
 ck("source no admitted fact",!source.includes("native_decide")&&!source.includes("sorry")&&!source.includes("#eval"));
 ck("checker antecedent explicit",t.public_types.find(x=>x.name==="checkCertificate_sound").complete_header.includes("hCheck : checkCertificate c p n=true"));
 ck("grid antecedent explicit",t.public_types.find(x=>x.name==="rejectControlGrid_sound").complete_header.includes("hCheck : rejectControlGrid q L N P=true"));
 return {schema:"P196_ORIGINAL_FINITE196_SEARCH_STATIC_CHECKS_V1",status:rows.every(x=>x.ok)?"PASS":"FAIL",comparisons:rows.length,passed:rows.filter(x=>x.ok).length,failed:rows.filter(x=>!x.ok).length,checks:rows,scope:"Static original-source/type/closure and recorded search-result binding only; no rerun of search or Lean."};
}
