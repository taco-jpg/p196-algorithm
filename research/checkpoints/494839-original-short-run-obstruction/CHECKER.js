function checkShortRun(raw,pins,H){
 const rows=[],ck=(name,ok)=>rows.push({name,ok:!!ok});
 for(const [k,p] of Object.entries(pins))ck("input:"+k,H.equal(H.textPin(raw[k]),p));
 const d=JSON.parse(raw.declarations),t=JSON.parse(raw.types),c=JSON.parse(raw.contracts),cl=JSON.parse(raw.closure),
 parent=JSON.parse(raw.parent_api),pc=JSON.parse(raw.parent_closure),actual=JSON.parse(raw.actual77),
 credit=JSON.parse(raw.credit),inv=JSON.parse(raw.addition_inverse),result=JSON.parse(raw.search_result);
 ck("sole import",raw.source.startsWith("import P196.CarrySwitchOriginalSingleStockCertificate\n"));
 ck("parent source",H.equal(H.textPin(raw.parent_source),parent.subject.source));
 ck("parent closure",H.equal(parent.complete_source_closure.reference,pins.parent_closure));
 ck("not admitted",!actual.providers.some(p=>p.source.git_blob===pins.source.git_blob));
 ck("three declarations",d.declarations.length===3&&d.count===3);
 ck("three full types",t.public_types.length===3);
 ck("whole driver",t.whole_driver_utf8===raw.driver);
 for(const x of d.declarations){
  ck("decl source:"+x.name,H.equal(x.source,pins.source));
  ck("decl extent:"+x.name,raw.source.slice(x.start_utf16,x.end_utf16)===x.complete_declaration);
  ck("decl hash:"+x.name,H.equal(H.textPin(x.complete_declaration),x.declaration_identity));
  ck("header hash:"+x.name,H.equal(H.textPin(x.complete_header),x.header_identity));
  ck("no infinite premise:"+x.name,!/ActualProfile|hLow|GreatestActual/.test(x.complete_header));
 }
 for(const x of t.public_types){
  const own=d.declarations.find(y=>y.name===x.name);
  ck("type header:"+x.name,own?.complete_header===x.complete_header);
  ck("example extent:"+x.name,raw.driver.slice(x.driver_start_utf16,x.driver_end_utf16)===x.full_example);
  ck("example hash:"+x.name,H.equal(H.textPin(x.full_example),x.example_identity));
  ck("type owner:"+x.name,H.equal(x.source,pins.source)&&H.equal(x.driver,pins.driver));
  ck("exact import:"+x.name,x.full_example.includes("exact "+x.qualified_name+" "));
 }
 ck("audit order",H.equal([...raw.driver.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),t.ordered_qualified_audits));
 ck("inverse source",inv.after.source_utf8===raw.source&&inv.before.source_utf8==="");
 ck("inverse driver",inv.after.driver_utf8===raw.driver&&inv.before.driver_utf8==="");
 ck("credit source",H.equal(H.textPin(raw.finite196_source),credit.source));
 ck("credit target",H.equal(pins.source,credit.target));
 for(const x of credit.regions)ck("credit extent:"+x.start_utf16,raw.finite196_source.slice(x.start_utf16,x.end_utf16)===x.full_text);
 const transformed=(credit.regions[0].full_text+credit.regions[1].full_text.split("\n").map(x=>x.startsWith("  ")?x.slice(2):x).join("\n").trimEnd()).trimEnd();
 ck("credit transform",transformed===credit.result_utf8);
 ck("credit new body",d.declarations[0].complete_declaration.split(":= by\n").slice(1).join(":= by\n").trimEnd()===transformed);
 const wm=new Map(c.whole_suppliers.map(x=>[x.module,x]));
 ck("42contracts18suppliers",c.count===42&&c.contracts.length===42&&wm.size===18);
 for(const x of c.whole_suppliers)ck("supplier:"+x.module,H.equal(H.textPin(x.complete_source_utf8),x.source));
 for(const x of c.contracts){
  const w=wm.get(x.module);
  ck("contract owner:"+x.qualified_name,!!w&&H.equal(w.source,x.source));
  ck("contract body:"+x.qualified_name,w?.complete_source_utf8.slice(x.source_start_utf16,x.source_end_utf16)===x.full_declaration);
  ck("contract hash:"+x.qualified_name,H.equal(H.textPin(x.full_declaration),x.declaration_identity));
 }
 const growth=c.contracts.find(x=>x.name==="supplied_nondepleting_period_growth"),declared=parent.own_declarations.find(x=>x.name===growth.name);
 ck("growth API body",growth.full_declaration===declared.full_declaration);
 ck("growth API extent",raw.parent_source.slice(declared.source_start_utf16,declared.source_end_utf16)===declared.full_declaration);
 ck("growth API body hash",H.equal(H.textPin(declared.full_declaration),declared.declaration_identity));
 ck("growth source",H.equal(growth.source,parent.subject.source));
 const nodes=new Map(cl.modules.map(x=>[x.module,x])),topo=new Map(cl.topological_order.map((x,i)=>[x,i]));
 ck("77modules113edges",cl.modules.length===77&&nodes.size===77&&topo.size===77&&cl.edges.length===113);
 ck("own source",H.equal(nodes.get(cl.root)?.source,pins.source));
 for(const x of cl.modules){
  ck("module topo:"+x.module,topo.has(x.module));
  if(x.status==="QUALIFIED_ORIGINAL_PROVIDER_EXACT_SCOPE_REUSED"){
   const p=actual.providers.find(y=>y.module===x.module);
   ck("qualified source:"+x.module,!!p&&H.equal(p.source,x.source));
   ck("qualified object:"+x.module,!!p&&H.equal(p.object,x.object));
   ck("qualified imports:"+x.module,!!p&&H.equal(p.imports,x.imports));
  }else ck("pending no object:"+x.module,x.object==null);
  if(x.module!==cl.root){const old=pc.modules.find(y=>y.module===x.module);ck("parent unchanged:"+x.module,!!old&&H.equal(old.source,x.source));}
  for(const imported of x.imports.filter(y=>y!=="Std"))ck("dependency before:"+x.module+"<-"+imported,nodes.has(imported)&&topo.get(imported)<topo.get(x.module));
 }
 for(const e of cl.edges)ck("edge:"+e.from+"<-"+e.to,nodes.get(e.from)?.imports.includes(e.to));
 ck("71qualified",cl.modules.filter(x=>x.status==="QUALIFIED_ORIGINAL_PROVIDER_EXACT_SCOPE_REUSED").length===71);
 ck("search unchanged",result.status==="COMPLETE_DECLARED_FINITE_GRID"&&result.stats.testedStartPeriodPairs===1279296);
 ck("cloud cap8 below10",result.stats.maxHalfRunLength===8&&result.stats.maxHalfRunLength<=10);
 const last=d.declarations.find(x=>x.name==="no_finite_dominant_period_of_short_runs");
 ck("no period upper bound",!last.complete_header.includes("hpP")&&!last.complete_header.includes("p≤"));
 ck("finite cap explicit",last.complete_header.includes("hShort")&&last.complete_header.includes(".2≤10"));
 ck("same reserve",last.complete_header.includes("Realizes q L threshold c (2*p+3) n"));
 ck("finite dominance",last.complete_header.includes("hDominates")&&last.complete_header.includes("stockLengths"));
 ck("no concrete proof claim",!raw.source.includes("native_decide")&&!raw.source.includes("sorry")&&!raw.source.includes("#eval"));
 return {schema:"P196_SHORT_RUN_OBSTRUCTION_STATIC_CHECKS_V1",status:rows.every(x=>x.ok)?"PASS":"FAIL",comparisons:rows.length,passed:rows.filter(x=>x.ok).length,failed:rows.filter(x=>!x.ok).length,checks:rows,scope:"Static source/type/public-supplier/closure and separate arithmetic-evidence binding; no Lean or search execution."};
}
