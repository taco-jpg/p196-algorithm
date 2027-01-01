function checkPreventiveTransport(state, beforeAPI, api, source, driver, inverse, ctx, H) {
 const rows=[]; const ok=(name,value)=>rows.push({name,pass:!!value});
 const eq=(name,a,b)=>ok(name,H.equal(a,b));
 const imports=s=>Array.from(s.matchAll(/^import[ \t]+([^\r\n]+)$/gm),m=>m[1].trim());
 const normalizeAudit=(s,namespace)=>s.includes(".")?s:namespace+"."+s;
 const auditNames=s=>Array.from(s.matchAll(/^#print axioms[ \t]+([^\s]+)[ \t]*$/gm),m=>m[1]);
 eq("current source pin",H.textPin(source),state.source);
 eq("unchanged driver pin",H.textPin(driver),state.driver);
 eq("inverse before identity",H.textPin(inverse.whole_before_utf8),state.prior_source);
 eq("inverse after identity",H.textPin(inverse.whole_after_utf8),state.source);
 eq("inverse current text",inverse.whole_after_utf8,source);
 eq("inverse original API text",inverse.whole_before_utf8,beforeAPI.whole_source_utf8);
 let forward=inverse.whole_before_utf8,delta=0;
 const regs=inverse.regions.slice().sort((a,b)=>a.start_utf16-b.start_utf16);
 for(let i=0;i<regs.length;i++){
  const r=regs[i],p=r.start_utf16+delta;
  eq("region "+i+" exact before",forward.slice(p,p+r.before.length),r.before);
  forward=forward.slice(0,p)+r.after+forward.slice(p+r.before.length);delta+=r.after.length-r.before.length;
 }
 eq("whole exact forward",forward,source);
 let reverse=source;
 for(let i=regs.length-1;i>=0;i--){
  const r=regs[i],priorDelta=regs.slice(0,i).reduce((n,x)=>n+x.after.length-x.before.length,0),p=r.start_utf16+priorDelta;
  eq("region "+i+" exact after",reverse.slice(p,p+r.after.length),r.after);
  reverse=reverse.slice(0,p)+r.before+reverse.slice(p+r.after.length);
 }
 eq("whole exact reverse",reverse,inverse.whole_before_utf8);
 eq("imports unchanged",imports(source),imports(inverse.whole_before_utf8));
 eq("API source",api.subject.source,state.source);eq("API driver",api.subject.driver,state.driver);
 eq("API whole source",api.whole_source_utf8,source);
 eq("API whole driver",api.complete_public_type_driver.whole_utf8,driver);
 eq("driver bytes unchanged",driver,beforeAPI.complete_public_type_driver.whole_utf8);
 eq("all declaration names",api.own_declarations.map(x=>x.name),beforeAPI.own_declarations.map(x=>x.name));
 const changed=[];
 for(let i=0;i<api.own_declarations.length;i++){
  const d=api.own_declarations[i],p=beforeAPI.own_declarations[i],key="declaration "+d.name;
  eq(key+" full current extent",source.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);
  eq(key+" current header extent",source.slice(d.source_header_start_utf16,d.source_header_end_utf16),d.full_header);
  eq(key+" complete header unchanged",d.full_header,p.full_header);
  eq(key+" full type unchanged",d.full_type,p.full_type);
  eq(key+" source identity",d.source,state.source);
  eq(key+" header hash",H.textPin(d.full_header),d.header_identity);
  eq(key+" whole declaration hash",H.textPin(d.full_declaration),d.declaration_identity);
  if(d.full_declaration!==p.full_declaration)changed.push(d.name);
 }
 const expectedChanged=[...new Set(regs.map(x=>x.changed_declaration??x.declaration))];
 eq("only declared proof bodies changed",changed.slice().sort(),expectedChanged.slice().sort());
 eq("public type count",api.public_types.length,beforeAPI.public_types.length);
 for(let i=0;i<api.public_types.length;i++){
  const t=api.public_types[i],p=beforeAPI.public_types[i],d=api.own_declarations.find(x=>x.qualified_name===t.qualified_name),key="type "+t.qualified_name;
  ok(key+" declaration exists",!!d);if(!d)continue;
  eq(key+" exact full header",t.full_header,p.full_header??p.complete_source_header);
  eq(key+" exact complete type",t.full_type,p.full_type??p.complete_source_type);
  eq(key+" full example unchanged",t.full_imported_example,p.full_imported_example??p.complete_imported_example);
  eq(key+" complete driver extent",driver.slice(t.driver_start_utf16,t.driver_end_utf16),t.full_imported_example);
  eq(key+" source declaration extent",source.slice(t.source_start_utf16,t.source_end_utf16),d.full_declaration);
  eq(key+" source header extent",source.slice(t.source_header_start_utf16,t.source_header_end_utf16),t.full_header);
  eq(key+" example hash",H.textPin(t.full_imported_example),t.example_identity);
  eq(key+" header hash",H.textPin(t.full_header),t.header_identity);
  eq(key+" source",t.source,state.source);eq(key+" driver",t.driver,state.driver);
  eq(key+" declaration locator",t.api_declaration_locator,["own_declarations",api.own_declarations.indexOf(d)]);
 }

 const sourceAudits=auditNames(source).map(x=>normalizeAudit(x,api.subject.namespace));
 const driverAudits=auditNames(driver).map(x=>normalizeAudit(x,api.subject.namespace));
 eq("source audits literal",auditNames(source),auditNames(inverse.whole_before_utf8));
 eq("driver audit labels literal",driverAudits,api.ordered_qualified_audits);
 eq("source qualified audit labels",sourceAudits,api.ordered_qualified_audits);
 eq("historical audit rows retained",api.ordered_audits,beforeAPI.ordered_audits);
 eq("driver full examples",api.complete_public_type_driver.examples,api.public_types.map(x=>x.full_imported_example));
 const cl=api.complete_source_closure,prior=beforeAPI.complete_source_closure;
 eq("closure module names",cl.modules.map(x=>x.module),prior.modules.map(x=>x.module));
 eq("closure order retained",cl.topological_order,prior.topological_order);
 const by=new Map(cl.modules.map(x=>[x.module,x])),positions=new Map(cl.topological_order.map((m,i)=>[m,i]));
 for(const r of cl.modules){
  const p=prior.modules.find(x=>x.module===r.module),base=ctx.graph.modules.find(x=>x.module===r.module)??p,repl=ctx.replacements.find(x=>x.module===r.module),key="owner "+r.module;
  eq(key+" imports",r.imports,p.imports);
  eq(key+" current source",r.source,repl?repl.source:base.source);
  for(const dep of r.imports)if(dep.startsWith("P196.")||by.has(dep)){
   ok(key+" dependency "+dep,by.has(dep));
   ok(key+" earlier "+dep,positions.get(dep)<positions.get(r.module));
  }
  if(repl){ok(key+" no renamed binary",r.object===null);ok(key+" source-only explicit",/SOURCE|PENDING/.test(r.status));}
  else if(base.object?.git_blob)eq(key+" qualified object literal",r.object,base.object);
 }
 eq("closure includes own source",by.get(state.module)?.source,state.source);
 const qualified=cl.modules.filter(x=>x.object?.git_blob);
 eq("closure module count",cl.counts.modules,cl.modules.length);
 eq("qualified count",cl.counts.qualified_providers,qualified.length);
 eq("pending parents count",cl.counts.pending_parent_sources,cl.modules.length-qualified.length-1);
 eq("qualified object byte count",cl.counts.qualified_object_bytes,qualified.reduce((n,x)=>n+(x.object.bytes??0),0));
 for(const c of api.current_defining_contract_overrides.contracts){
  const ds=ctx.declarationsByModule[c.module],d=ds.find(x=>x.qualified_name===c.qualified_name||x.name===c.name),key="current contract "+c.module+"."+c.name;
  ok(key+" known repair source",!!d);if(!d)continue;
  eq(key+" exact header",c.full_header,d.full_header);eq(key+" exact whole declaration",c.full_declaration,d.full_declaration);
  eq(key+" source",c.source,d.source);eq(key+" offsets",[c.source_start_utf16,c.source_end_utf16],[d.source_start_utf16,d.source_end_utf16]);
 }
 eq("historical full contracts retained",api.direct_defining_contracts,beforeAPI.direct_defining_contracts);
 eq("current override count",api.current_defining_contract_overrides.count,api.current_defining_contract_overrides.contracts.length);
 eq("source overlay",api.current_source_owner_overlay,ctx.overlayPin);
 eq("all execution counters zero",Object.values(api.execution),Object.values(api.execution).map(()=>0));
 eq("native failure not claimed",api.proof_delta.native_failure_claimed,false);
 eq("scope separation",api.selection_scope,state.scope==="OUTSIDE_FIXED37"?"OUTSIDE_FIXED37_SOURCE_ONLY":"ALREADY_SELECTED_FIXED37_MODULE_FRESH_PROOF_SOURCE_ONLY");
 eq("Root original36 adoption pending",api.original36_boundary.complete_adoption,"PENDING_ROOT");
 return {schema:"P196_ORIGINAL36_PREVENTIVE_STATIC_CHECKS_V1",module:state.module,subject:api.subject,status:rows.every(x=>x.pass)?"PASS_STATIC_SOURCE_ONLY":"FAIL",comparisons:rows.length,failed:rows.filter(x=>!x.pass),checks:rows,execution:api.execution};
}