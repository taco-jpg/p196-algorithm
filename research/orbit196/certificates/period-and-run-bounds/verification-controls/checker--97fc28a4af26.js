function checkPeriodicRunBounds(x,H){
 const checks=[];const check=(name,ok)=>checks.push({name,ok:!!ok});const eq=(n,a,b)=>check(n,H.equal(a,b));const pin=(n,raw,p)=>eq(n,H.textPin(raw),p);
 pin("subject source",x.source,x.subject.source);pin("subject driver",x.driver,x.subject.driver);
 eq("direct import",x.source.match(/^import .+$/gm),["import P196.CarrySwitchOriginalSingleStockCertificate"]);
 eq("driver import",x.driver.match(/^import .+$/gm),["import "+x.subject.module]);
 check("no noncomputable value definition",!/^(?:noncomputable )?(?:def|abbrev)\b/m.test(x.source));
 check("no forbidden proof tokens",!/\b(sorry|admit|native_decide|axiom|unsafe)\b/.test(x.source.replace(/\/-[\s\S]*?-\//g," ").replace(/--[^\n]*/g," ")));
 eq("six declarations",x.declarations.declarations.length,6);eq("four public",x.declarations.declarations.filter(r=>!r.private).length,4);eq("two private",x.declarations.declarations.filter(r=>r.private).length,2);
 for(const d of x.declarations.declarations){
  eq("declaration owner "+d.name,d.source,x.subject.source);eq("declaration span "+d.name,x.source.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);
  pin("declaration identity "+d.name,d.full_declaration,d.declaration_identity);pin("header identity "+d.name,d.full_header,d.header_identity);
  check("header prefix "+d.name,d.full_declaration.startsWith(d.full_header+" :=")||d.full_declaration.startsWith(d.full_header+"\n"));
 }
 eq("four complete public types",x.types.types.length,4);
 for(const t of x.types.types){
  const d=x.declarations.declarations.find(d=>d.name===t.name);
  eq("type full header "+t.name,t.full_header,d.full_header);
  eq("type header span "+t.name,x.source.slice(t.source_start_utf16,t.source_end_utf16),t.full_header);
  eq("type example span "+t.name,x.driver.slice(t.driver_start_utf16,t.driver_end_utf16),t.full_example);
  pin("type identity "+t.name,t.full_type,t.type_identity);pin("example identity "+t.name,t.full_example,t.example_identity);
  eq("source type owner "+t.name,t.source,x.subject.source);eq("driver type owner "+t.name,t.driver,x.subject.driver);
  eq("complete example "+t.name,t.full_example,"example :\n    "+t.full_type+" :=\n  @"+t.qualified_name+"\n");
  check("no cofinal actual hypothesis "+t.name,!/\b(ActualProfile|GreatestActual|hLow)\b/.test(t.full_type));
 }
 const publicNames=x.declarations.declarations.filter(d=>!d.private).map(d=>d.qualified_name);
 eq("ordered types",x.types.types.map(t=>t.qualified_name),publicNames);
 eq("source audits",[...x.source.matchAll(/^#print axioms (\S+)$/gm)].map(m=>x.subject.namespace+"."+m[1]),publicNames);
 eq("driver audits",[...x.driver.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),publicNames);
 const sources=new Map(x.contracts.whole_sources.map(s=>[s.module,s]));
 eq("thirty project contracts",x.contracts.contracts.length,30);eq("fourteen project owners",sources.size,14);
 for(const s of sources.values())pin("whole supplier "+s.module,s.full_source_utf8,s.source);
 for(const c of x.contracts.contracts){
  const s=sources.get(c.module);eq("contract owner "+c.qualified_name,c.source,s.source);
  eq("contract span "+c.qualified_name,s.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);
  pin("contract declaration "+c.qualified_name,c.full_declaration,c.declaration_identity);pin("contract header "+c.qualified_name,c.full_header,c.header_identity);
  check("contract header prefix "+c.qualified_name,c.full_declaration.startsWith(c.full_header));
  const q=c.current_qualification;
  if(q.path[0]==="providers"){eq("contract current authority "+c.qualified_name,q.document,x.actual94pin);const p=x.actual94.providers[q.path[1]];eq("contract qualified source "+c.qualified_name,[p.module,p.source],[c.module,c.source]);}
  else eq("fresh parent contract "+c.qualified_name,[c.module,c.source,q.document],[x.parent.subject.module,x.parent.subject.source,x.parentPin]);
 }
 eq("thirteen standard contracts",x.std.contracts.length,13);eq("six official standard files",x.std.whole_sources.length,6);
 for(const s of x.std.whole_sources){pin("SDK full source "+s.source.git_blob,s.full_source_utf8,s.source);check("SDK frozen version "+s.source.git_blob,s.url.includes("/v4.19.0/"));}
 for(const c of x.std.contracts){const s=x.std.whole_sources.find(s=>s.source.git_blob===c.source.git_blob);eq("SDK declaration span "+c.qualified_name,s.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);pin("SDK declaration "+c.qualified_name,c.full_declaration,c.declaration_identity);pin("SDK header "+c.qualified_name,c.full_header,c.header_identity);}
 eq("closure 77",x.closure.modules.length,77);eq("closure 75 qualified",x.closure.modules.filter(m=>m.object).length,75);eq("closure fresh parent plus own",x.closure.modules.filter(m=>!m.object).map(m=>m.module),[x.parent.subject.module,x.subject.module]);
 eq("current actual94",x.actual94.counts.total,94);eq("current1000",x.current.count,1000);eq("current exclusion length",x.current.excluded_source_ids.length,1000);eq("unique exclusions",new Set(x.current.excluded_source_ids).size,1000);
 check("new source unconsumed",!x.current.excluded_source_ids.includes(x.subject.source.git_blob));check("fresh parent unconsumed",!x.current.excluded_source_ids.includes(x.parent.subject.source.git_blob));
 check("old parent consumed",x.current.excluded_source_ids.includes(x.parent.current_source_correction.historical_source.git_blob));
 for(const m of x.closure.modules.filter(m=>m.object)){
  const q=m.qualification,p=x.actual94.providers[q.path[1]];
  eq("module current authority "+m.module,q.document,x.actual94pin);eq("module tuple "+m.module,[m.module,m.source,m.object,m.imports],[p.module,p.source,p.object,p.imports]);eq("module full scope "+m.module,m.original_scope_record,p);
 }
 const order=x.closure.topological_order;eq("unique closure order",new Set(order).size,77);eq("all modules ordered",new Set(order).size,x.closure.modules.length);
 for(const e of x.closure.edges){check("dependency order "+e.from+" -> "+e.to,order.indexOf(e.to)>=0&&order.indexOf(e.to)<order.indexOf(e.from));check("declared import edge "+e.from+" -> "+e.to,x.closure.modules.find(m=>m.module===e.from).imports.includes(e.to));}
 eq("new edge",x.closure.edges.at(-1),{from:x.subject.module,to:x.parent.subject.module});
 eq("whole addition source",x.addition.after.source_utf8,x.source);eq("whole addition driver",x.addition.after.driver_utf8,x.driver);eq("empty addition source",x.addition.before.source_utf8,"");eq("empty addition driver",x.addition.before.driver_utf8,"");
 eq("growth theorem unchanged",x.parent.own_declarations.find(d=>d.name==="supplied_nondepleting_period_growth").full_declaration,x.historicalParent.own_declarations.find(d=>d.name==="supplied_nondepleting_period_growth").full_declaration);
 const donor=x.contracts.contracts.find(c=>c.name==="actual_stock_length_decomposition").full_declaration;
 const adapter=x.declarations.declarations.find(d=>d.name==="actual_expanded_length").full_declaration.split(":= by\n")[1];
 check("credited private reduction",donor.replace(/\s/g,"").includes(adapter.replace(/\s/g,"")));
 check("induction generalizes bound",x.declarations.declarations.find(d=>d.name==="expand_length_le").full_declaration.includes("revert hBound\n  induction rs"));
 check("existing period count reused",x.source.includes("profile_growth_count_period_mul c p k hReturn"));
 check("same supplied clock",x.types.types[2].full_type.includes("actualRuns q L (n+p*k)"));
 check("uniform bound conclusion",x.types.types[3].full_type.includes("¬ Realizes q L threshold c (2*p+3) n"));
 const findings=checks.filter(c=>!c.ok).map(c=>c.name);
 return {schema:"P196_ORIGINAL_PERIODIC_RUN_BOUNDS_STATIC_RESULTS_V1",status:findings.length?"FINDINGS":"PASS_STATIC_SOURCE_AND_METADATA_ONLY",comparisons:checks.length,findings,checks,execution:{Lean:0,source:0,driver:0,provider:0,native:0,original_endpoint:0}};
}
