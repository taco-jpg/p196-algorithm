
function checkNative37NormalizationRepair(I,H){
 const checks=[],findings=[];
 function ck(name,condition,detail=null){const row={index:checks.length,name,pass:!!condition};if(detail!==null)row.detail=detail;checks.push(row);if(!condition)findings.push(row);}
 function eq(name,a,b){ck(name,H.equal(a,b));}
 function pin(name,raw,p){eq(name,H.textPin(raw),p);}
 function imports(raw){return [...raw.matchAll(/^import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);}
 function audits(raw){return [...raw.matchAll(/^#print axioms\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);}
 const spec=I.spec,before=spec.before,after=spec.after,driver=I.driver.full_utf8;
 pin("before source whole identity",before,spec.before_pin);
 pin("fresh source whole identity",after,spec.after_pin);
 pin("unchanged driver whole identity",driver,spec.driver_pin);
 ck("fresh source differs from consumed original",spec.before_pin.git_blob!==spec.after_pin.git_blob);
 pin("prior API whole identity",I.prior_API.full_utf8,I.prior_API.pin);
 const prior=JSON.parse(I.prior_API.full_utf8);
 const parentAPI=JSON.parse(I.parent.API.full_utf8),parentPeer=JSON.parse(I.parent.peer.full_utf8),parentModule=parentAPI.subject.module;
 pin("current parent API whole identity",I.parent.API.full_utf8,I.parent.API.pin);pin("current parent peer whole identity",I.parent.peer.full_utf8,I.parent.peer.pin);
 eq("current parent peer source",parentPeer.subject.source,parentAPI.subject.source);eq("current parent peer API",parentPeer.subject.API,I.parent.API.pin);
 eq("current parent peer closed",parentPeer.status,"CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE");
 eq("prior API original source",prior.subject.source,spec.before_pin);
 eq("prior API unchanged driver",prior.subject.driver,spec.driver_pin);
 eq("literal driver bytes",driver,prior.subject.full_driver_utf8);
 eq("literal imports",imports(before),imports(after));
 eq("source audit sequence preserved",audits(before),audits(after));
 eq("source driver audit sequence",audits(after),audits(driver));
 eq("audit sequence equals prior API",audits(after),prior.ordered_axiom_audits);
 const code=H.maskLean(after);
 ck("no new admission placeholders or native tactic",!/\b(sorry|admit|axiom|native_decide)\b/.test(code));
 const bd=H.contractDeclarations(before),ad=H.contractDeclarations(after);
 eq("declaration count",ad.length,bd.length);
 const changed=[];
 for(let i=0;i<bd.length;i++){
  const b=bd[i],a=ad[i];
  eq("header "+i,a.full_header,b.full_header);eq("name "+i,a.name,b.name);eq("visibility "+i,a.private,b.private);
  if(a.full_declaration!==b.full_declaration)changed.push(a.name);
  else ck("unrelated whole body literal "+i,true);
 }
 eq("only measured declarations changed",changed,spec.declaration_joins.filter(x=>!x.body_literal).map(x=>x.name));
 let forward=before;
 for(const [i,r]of spec.regions.entries()){
  const at=forward.indexOf(r.before_fragment);
  ck("unique forward region "+i,at>=0&&forward.indexOf(r.before_fragment,at+1)<0);
  forward=forward.replace(r.before_fragment,r.after_fragment);
 }
 eq("complete forward inverse",forward,after);
 let reverse=after;
 for(const [i,r]of [...spec.regions].reverse().entries()){
  const at=reverse.indexOf(r.after_fragment);ck("unique reverse region "+i,at>=0&&reverse.indexOf(r.after_fragment,at+1)<0);
  reverse=reverse.replace(r.after_fragment,r.before_fragment);
 }
 eq("complete reverse inverse",reverse,before);
 pin("whole measured stdout identity",I.diagnostic.full_utf8,I.diagnostic.pin);
 ck("measured stdout contains source error",I.diagnostic.full_utf8.includes("error:"));
 ck("measured stdout is not native acceptance",I.diagnostic.full_utf8.includes("sorryAx"));
 pin("source inverse whole identity",I.source_inverse.full_utf8,I.source_inverse.pin);
 const inv=JSON.parse(I.source_inverse.full_utf8);
 eq("inverse before source",inv.before.source,spec.before_pin);eq("inverse before bytes",inv.before.full_utf8,before);
 eq("inverse after source",inv.after.source,spec.after_pin);eq("inverse after bytes",inv.after.full_utf8,after);
 eq("inverse regions",inv.regions,spec.regions);eq("inverse unchanged driver",inv.driver.full_utf8,driver);
 for(const [key,w]of Object.entries(I.authority_records)){pin("authority "+key,w.full_utf8,I.authority[key]);}
 const registry=JSON.parse(I.authority_records.providers.full_utf8);
 eq("actual195 provider count",registry.providers.length,195);
 ck("fresh source has no qualified object",!registry.providers.some(p=>p.source?.git_blob===spec.after_pin.git_blob));
 ck("explicitly uninvoked original has no qualified object",!registry.providers.some(p=>p.source?.git_blob===spec.before_pin.git_blob));
 const current=JSON.parse(I.authority_records.current.full_utf8);
 ck("current record remains exact authority",!!current&&typeof current==="object");
 const docs={},old={};
 for(const [label,w]of Object.entries(I.docs)){
  pin("current whole component "+label,w.full_utf8,w.pin);docs[label]=JSON.parse(w.full_utf8);
  const bw=I.prior_docs[label];pin("prior whole component "+label,bw.full_utf8,bw.pin);old[label]=JSON.parse(bw.full_utf8);
  if(docs[label].subject?.source)eq("component subject "+label,docs[label].subject.source,spec.after_pin);
 }
 const ds=docs.DECLARATIONS,ts=docs.TYPES,cs=docs.CONTRACTS,sd=docs.SDK,cl=docs.CLOSURE,re=docs.REUSE;
 eq("full declaration source",ds.full_source_utf8,after);eq("complete declaration rows",ds.declarations.length,ad.length);
 function fullRow(label,r,raw){
  ck(label+" extent",Number.isInteger(r.source_start_utf16)&&Number.isInteger(r.source_end_utf16));
  eq(label+" exact whole body",raw.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);
  eq(label+" start byte",H.textPin(raw.slice(0,r.source_start_utf16)).bytes,r.source_start_byte);
  eq(label+" end byte",H.textPin(raw.slice(0,r.source_end_utf16)).bytes,r.source_end_byte);
  if(r.header_identity)pin(label+" header identity",r.full_header,r.header_identity);
  if(r.declaration_identity)pin(label+" declaration identity",r.full_declaration,r.declaration_identity);
  ck(label+" header contained",r.full_declaration.includes(r.full_header));
 }
 for(let i=0;i<ds.declarations.length;i++){const r=ds.declarations[i];eq("declaration source "+i,r.source,spec.after_pin);eq("declaration parser body "+i,r.full_declaration,ad[i].full_declaration);fullRow("own "+i,r,after);}
 eq("public type count",ts.types.length,prior.public_types.length);
 eq("public names cover exactly declarations",ts.types.map(r=>r.name),ad.filter(r=>!r.private).map(r=>r.name));
 eq("complete driver body",ts.full_driver_utf8,driver);eq("complete driver audits",ts.ordered_axiom_audits,audits(driver));
 for(let i=0;i<ts.types.length;i++){
  const r=ts.types[i],o=old.TYPES.types[i];
  eq("public type source "+i,r.source,spec.after_pin);
  eq("literal complete public source header "+i,r.complete_source_type,o.complete_source_type);
  eq("literal full imported type "+i,r.complete_imported_type,o.complete_imported_type);
  eq("literal full imported example "+i,r.complete_imported_example,o.complete_imported_example);
  eq("source type exact extent "+i,after.slice(r.source_start_utf16,r.source_end_utf16).trim(),r.complete_source_type.trim());
  eq("source type start byte "+i,H.textPin(after.slice(0,r.source_start_utf16)).bytes,r.source_start_byte);
  eq("source type end byte "+i,H.textPin(after.slice(0,r.source_end_utf16)).bytes,r.source_end_byte);
  eq("driver example exact extent "+i,driver.slice(r.driver_start_utf16,r.driver_end_utf16),r.complete_imported_example);
  pin("type identity "+i,r.complete_imported_type,r.type_identity);pin("example identity "+i,r.complete_imported_example,r.example_identity);
 }
 function qualified(label,q){
  if(q?.module===parentModule){eq(label+" pending source",q.source,parentAPI.subject.source);if(q.API)eq(label+" pending API",q.API,I.parent.API.pin);if(q.peer)eq(label+" pending peer",q.peer,I.parent.peer.pin);ck(label+" pending object not admitted",q.object==null);return;}
  const i=registry.providers.findIndex(p=>p.module===q.module),p=registry.providers[i];
  ck(label+" exact module",i>=0);if(!p)return;
  eq(label+" provider path",q.path,"providers["+i+"]");eq(label+" provider index",q.provider_index,i);
  eq(label+" source",q.source,p.source);eq(label+" object",q.object,p.object);
  eq(label+" authority",q.authority,I.authority.providers);
  eq(label+" status",q.status,"QUALIFIED_ACTUAL195");
 }
 eq("closure root",cl.root,prior.subject.module);
 eq("closure counts unchanged",cl.counts,old.CLOSURE.counts);
 eq("closure edges unchanged",cl.edges,old.CLOSURE.edges);
 eq("closure standard edges unchanged",cl.standard_edges,old.CLOSURE.standard_edges);
 eq("closure order unchanged",cl.topological_order,old.CLOSURE.topological_order);
 eq("closure current authority",cl.current_authority,I.authority);
 const nodes=new Map(cl.nodes.map(n=>[n.module,n])),seen=new Set();
 for(let i=0;i<cl.nodes.length;i++){
  const n=cl.nodes[i],o=old.CLOSURE.nodes[i];pin("closure whole source "+i,n.full_source_utf8,n.source);eq("closure imports "+i,imports(n.full_source_utf8),n.imports);eq("closure module "+i,n.module,o.module);
  for(const im of n.imports.filter(x=>x.startsWith("P196.")))ck("topological owner "+i+":"+im,seen.has(im));
  if(n.module===cl.root){eq("own source closure",n.source,spec.after_pin);eq("own object absent",n.object,null);eq("own pending status",n.status,"SOURCE_ONLY_UNCOMPILED");}
  else if(n.module===parentModule){eq("pending parent whole current source",n.full_source_utf8,parentAPI.subject.full_source_utf8);eq("pending parent source",n.source,parentAPI.subject.source);eq("pending parent object",n.object,null);qualified("pending parent",n.qualification);}
  else{eq("supplier bytes literal "+i,n.full_source_utf8,o.full_source_utf8);eq("supplier source literal "+i,n.source,o.source);eq("supplier object literal "+i,n.object,o.object);qualified("closure supplier "+i,n.qualification);}
  seen.add(n.module);
 }
 eq("closure unique modules",nodes.size,cl.nodes.length);
 for(const [which,document]of [["project",cs],["SDK",sd]]){
  eq(which+" contract count literal",document.contracts.length,old[which==="project"?"CONTRACTS":"SDK"].contracts.length);
  const owners=new Map(document.whole_sources.map(w=>[w.source.git_blob,w]));
  for(const [i,w]of document.whole_sources.entries()){pin(which+" whole owner "+i,w.full_source_utf8,w.source);if(which==="project"){if(w.module===parentModule)eq("pending whole contract owner current "+i,w.full_source_utf8,parentAPI.subject.full_source_utf8);else eq("project whole owner literal "+i,w.full_source_utf8,old.CONTRACTS.whole_sources[i].full_source_utf8);const ownerNode=nodes.get(w.module);ck("project owner belongs to complete cone "+i,!!ownerNode);if(ownerNode)eq("project owner closure source "+i,w.source,ownerNode.source);qualified("project whole owner "+i,w.qualification??ownerNode?.qualification);}else ck("official SDK release "+i,(w.official_url??"").includes("v4.19.0"));}
  for(const [i,r]of document.contracts.entries()){
    const w=owners.get(r.source.git_blob);ck(which+" contract owner "+i,!!w);if(w)fullRow(which+" contract "+i,r,w.full_source_utf8);
    const oldr=old[which==="project"?"CONTRACTS":"SDK"].contracts[i];
    eq(which+" defining header literal "+i,r.full_header,oldr.full_header);
    eq(which+" defining body literal "+i,r.full_declaration,oldr.full_declaration);
    if(r.module===parentModule)eq(which+" pending source current "+i,r.source,parentAPI.subject.source);else eq(which+" source identity literal "+i,r.source,oldr.source);
    if(which==="project"&&r.current_qualification)qualified("project contract "+i,r.current_qualification);
  }
 }
 eq("SDK whole owners literal",sd.whole_sources,old.SDK.whole_sources);
 eq("SDK contracts literal",sd.contracts,old.SDK.contracts);
 eq("SDK generated bindings literal",sd.generated_declaration_bindings,old.SDK.generated_declaration_bindings);
 eq("SDK Omega exact boundary literal",sd.inherited_Omega_SDK,old.SDK.inherited_Omega_SDK);
 eq("SDK default route literal",sd.default_import_route,old.SDK.default_import_route);
 const donors=new Map(re.whole_donors.map(w=>[w.source.git_blob,w]));
 for(const [i,w]of re.whole_donors.entries()){pin("reuse whole donor "+i,w.full_source_utf8,w.source);if(w.qualification?.object)qualified("reuse donor "+i,w.qualification);}
 eq("reuse count literal",re.rows.length,old.REUSE.rows.length);
 for(const [i,r]of re.rows.entries()){
  const w=donors.get(r.donor.source.git_blob);ck("reuse donor present "+i,!!w);
  if(w)fullRow("reuse donor "+i,r.donor,w.full_source_utf8);
  fullRow("reuse consumer "+i,r.consumer,after);
  eq("literal donor copy "+i,r.consumer.full_declaration,r.donor.full_declaration);
  if(r.donor.module===parentModule){const exact=parentAPI.own_declarations.find(d=>d.full_header===r.donor.full_header);ck("current pending literal donor exists "+i,!!exact);if(exact)eq("current pending donor body "+i,r.donor.full_declaration,exact.full_declaration);if(r.name!=="positive_stock_head")eq("unrelated pending donor body literal "+i,r.donor.full_declaration,old.REUSE.rows[i].donor.full_declaration);}else eq("reuse donor body remains literal "+i,r.donor.full_declaration,old.REUSE.rows[i].donor.full_declaration);
  eq("reuse consumer source current "+i,r.consumer.source,spec.after_pin);
 }
 eq("current qualification closure",docs.QUALIFICATION.closure,I.docs.CLOSURE.pin);
 eq("qualification supplier count includes exact pending parent",docs.QUALIFICATION.suppliers.length,cl.counts.qualified_providers+cl.counts.pending_parents);
 for(const [i,r]of docs.QUALIFICATION.suppliers.entries())qualified("qualification "+i,r.qualification);
 eq("addition full source",(docs.ADDITION.after.full_source_utf8??docs.ADDITION.after.source.full_source_utf8),after);eq("addition full driver",(docs.ADDITION.after.full_driver_utf8??docs.ADDITION.after.driver.full_driver_utf8),driver);
 eq("addition complete types",docs.ADDITION.imported_types,I.docs.TYPES.pin);
 eq("working packet full source",(docs.WORK.subject.full_source_utf8??docs.WORK.source_utf8),after);eq("working packet full driver",(docs.WORK.subject.full_driver_utf8??docs.WORK.driver_utf8),driver);
 eq("working current declarations",docs.WORK.declarations,I.docs.DECLARATIONS.pin);eq("working current full types",docs.WORK.full_type_packet,I.docs.TYPES.pin);
 eq("working original explicitly uninvoked",docs.WORK.original_status,"NATIVE37_EXPLICIT_UNINVOKED_PARENT_REJECTED");
 qualified("qualification pending parent",docs.QUALIFICATION.reviewed_pending_parent);
 eq("preventive copy changes only positive_stock_head",changed,["positive_stock_head"]);
 ck("copied impossible context explicitly closed",after.includes("· simp only [frontStock, if_neg hr] at hpos\n      omega"));
 eq("original source status in inverse",inv.before.status,"EXPLICIT_UNINVOKED_NATIVE37_PARENT_REJECTED");
 eq("measured donor original source",inv.measured_donor.source,I.measured_donor_original);
 eq("measured donor corrected source",inv.measured_donor.corrected_donor,parentAPI.subject.source);
 if(I.key==="reset37"){
  ck("measured hpos contradiction explicitly closed",after.includes("· simp only [frontStock, if_neg hr] at hpos\n      omega"));
  eq("Reset changed only positive_stock_head",changed,["positive_stock_head"]);
 }else if(I.key==="anchor37"){
  eq("Anchor changed only public proof body",changed,["scalar_single_stock_nonreset_anchor"]);
  ck("q6 nil witnesses reflexive",after.includes("⟨c, rfl, rfl, hc1.2.2.1, hLower, hc1.2.1⟩"));
  ck("q12 nil witnesses reflexive",after.includes("⟨c, rfl, rfl, hc1.2.2.1, hUpper⟩"));
  ck("q6 cons witness reflexive",after.includes("⟨r, rs, v, rfl, hv, hLower, hv.1⟩"));
  ck("q12 cons witness reflexive",after.includes("⟨r, rs, v, rfl, hv, hUpper⟩"));
 }else if(I.key==="twoprefix37"){
  eq("TwoPrefix changed only measured emission proofs",changed,["six_prefix_step","twelve_prefix_step"]);
  ck("q6 exact overflow-one emission change",after.includes("change (r + 0) % 10 + 7 = r-3\n    rcases hr with rfl | rfl <;> decide"));
  ck("q12 exact overflow-one emission change",after.includes("change (r + 1) % 10 + 2 = r+3\n    rcases hr with rfl | rfl <;> decide"));
  const emit=cs.contracts.find(r=>r.qualified_name==="Agent107.FoldedTransducer.emit");
  ck("qualified emit ignores next high in growth branch",emit?.full_declaration.includes("else (q + s.low) % 10 + s.delay.toNat"));
 }
 return {schema:"p196.native37.preventive_normalization_repair.static_checks.v1",subject:{module:prior.subject.module,source:spec.after_pin,driver:spec.driver_pin},status:findings.length?"STATIC_FINDINGS":"PASS_PURE_STATIC_ONLY",comparisons:checks.length,checks,findings,scope:"Whole byte/type/import/contract/reuse and exact preventive copied-proof/parent-delta checks only. Original Normalization was explicitly uninvoked. No compiler, kernel decision, native, endpoint or provider execution; fresh source qualification remains pending.",execution:{source_compiler_invocations:0,imported_driver_invocations:0,native_invocations:0,original_endpoint_requests:0,grid_evaluations:0}};
}
