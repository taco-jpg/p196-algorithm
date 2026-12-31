function checkCurrentAPI(q,H){
 const rows=[];const ck=(name,ok)=>rows.push({name,pass:!!ok});
 const a=JSON.parse(q.current_api.raw),b=JSON.parse(q.base_api.raw),iv=JSON.parse(q.inverse.raw),ix=JSON.parse(q.current_index.raw);
 const parents=JSON.parse(q.parent_container.raw),providers=JSON.parse(q.provider_graph.raw).providers;
 const root=JSON.parse(q.root_review.raw),inv=JSON.parse(q.inventory.raw),r=JSON.parse(q.receipt.raw),qr=JSON.parse(q.qualified.raw);
 const consumed=JSON.parse(q.consumed.raw),process=JSON.parse(q.process.raw);
 for(const [k,w]of Object.entries(q))ck("pin."+k,H.equal(H.textPin(w.raw),w.pin));
 ck("current.source",H.equal(a.subject.source,q.current.pin));ck("current.full_source",a.subject.source_text===q.current.raw);
 ck("current.status",a.status==="SOURCE_ONLY_UNCOMPILED_NATIVE_SUCCESSOR_PENDING");
 ck("current.inverse",H.equal(a.whole_inverse,q.inverse.pin));
 ck("historical.api",H.equal(a.inherited_api_bindings.previous_complete_api,q.base_api.pin));
 ck("contracts.literal",H.equal(a.direct_defining_contracts,b.direct_defining_contracts));
 ck("driver.literal",H.equal(a.public_type_audit,b.public_type_audit));
 ck("audits.literal",H.equal(a.ordered_audits,b.ordered_audits));
 ck("own.count",a.own_declarations.length===11);
 for(const d of a.own_declarations){
  const old=b.own_declarations.find(x=>x.name===d.name);
  ck("own.header."+d.name,d.full_header===old.full_header);
  ck("own.header_pin."+d.name,H.equal(H.textPin(d.full_header),d.header_identity));
  ck("own.decl_pin."+d.name,H.equal(H.textPin(d.full_declaration),d.declaration_identity));
  ck("own.source_pin."+d.name,H.equal(d.source,q.current.pin));
  ck("own.current_span."+d.name,q.current.raw.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  ck("own.exact_edit."+d.name,d.full_declaration===(d.name==="even_lower_caps_iff_five"?old.full_declaration.replace(iv.region.before,iv.region.after):old.full_declaration));
 }
 ck("parent.container",H.equal(a.complete_source_closure.containers[0].container,q.parent_container.pin));
 ck("parent.count",parents.modules.length===25&&a.current_provider_catalogue.length===25);
 ck("closure.count",a.complete_source_closure.module_count===26);
 ck("graph.order",H.equal(a.graph.topological_order,b.graph.topological_order));
 ck("graph.edges",H.equal(a.graph.project_edges,b.graph.project_edges));
 ck("graph.missing",a.graph.missing.length===0);ck("graph.cycles",a.graph.cycles.length===0);
 const order=a.graph.topological_order;
 for(const p of a.current_provider_catalogue){
  const row=parents.modules.find(x=>x.module===p.module),bound=providers.find(x=>x.module===p.module);
  ck("provider.source_text."+p.module,H.equal(H.textPin(row.source_text),row.source));
  ck("provider.source_binding."+p.module,H.equal(p.source,row.source));
  ck("provider.actual_source."+p.module,!!bound&&H.equal(p.source,bound.source));
  ck("provider.actual_object."+p.module,!!bound&&H.equal(p.object,bound.object));
  ck("provider.ready."+p.module,!!bound&&bound.status==="PASS_COPIED_NO_REENTRY"&&(p.status==="PASS_COPIED_NO_REENTRY"||(p.status==="ACTUAL_PASS_ORIGINAL_GUARD8"&&Number.isInteger(bound.original_guard8_index))||(p.status==="ACTUAL_ORIGINAL_GUARD9_SOURCE_AND_IMPORTED_TYPES_PASS"&&bound.original_source_run===52964289516&&bound.original_type_run===52964289516)));
  for(const im of row.imports.filter(x=>x.startsWith("P196.")))ck("import.order."+p.module+"->"+im,order.indexOf(im)>=0&&order.indexOf(im)<order.indexOf(p.module));
 }
 ck("pending.parents",a.current_pending_prerequisites.length===0);
 ck("source.pending_peer_historical",a.independent_peer.status==="PENDING_FRONTIER_FINAL_JOIN");
 ck("evidence.review",H.equal(a.current_outcome_basis.guard10_review,q.root_review.pin));
 ck("evidence.inventory",H.equal(root.inventory,q.inventory.pin));
 ck("evidence.run",root.run===52968982137&&inv.run===52968982137);
 ck("evidence.job",root.job===164000047962&&inv.job===164000047962);
 ck("evidence.original",H.equal(r.source,{git_blob:iv.original.git_blob,bytes:iv.original.bytes,sha256:iv.original.sha256}));
 ck("evidence.original_rejected",r.status==="REJECTED"&&r.exit_code===1&&!r.adoptable_object);
 ck("evidence.qualified_rejected",qr.status==="REJECTED"&&!qr.usable_fresh_object&&H.equal(qr.original,r));
 ck("evidence.stdout",r.stdout.bytes===q.stdout.pin.bytes&&r.stdout.sha256===q.stdout.pin.sha256);
 ck("evidence.stderr",r.stderr.bytes===0);
 ck("evidence.single_entry",r.original_invocations===1&&r.new_guard_source_compiler_invocations===1);
 ck("evidence.no_provider",r.dependency_cache_compiler_invocations===0);
 ck("evidence.consumed",consumed.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&consumed.reentry_allowed===false);
 ck("evidence.consumed_source",H.equal(consumed.target.source,r.source));
 ck("evidence.process_source",H.equal(process.source,r.source));
 ck("evidence.process_count",process.new_guard_source_compiler_invocations===1&&process.dependency_cache_compiler_invocations===0);
 ck("evidence.original_driver",H.equal(consumed.target.public_type_audit.source,q.driver.pin));
 ck("evidence.original_labels",H.equal(consumed.target.audits,a.ordered_audits.map(x=>x.expected_output)));
 const keys=["current","stdout","consumed","process","qualified","receipt"];
 const wanted=["source_2/SOURCE.lean.txt","source_2/STDOUT.txt","source_2/SOURCE_CONSUMED.json","source_2/PROCESS_STARTED.json","source_2/QUALIFIED_RECEIPT.json","source_2/RECEIPT.json"];
 for(let i=0;i<wanted.length;i++){
  const p=inv.files.find(x=>x.path===wanted[i]);
  const expected=i===0?r.source:q[keys[i]].pin;
  ck("inventory."+wanted[i],!!p&&p.git_blob===expected.git_blob&&p.bytes===expected.bytes&&p.sha256===expected.sha256);
 }
 for(const k of ["source","driver","api","inverse","work","checks","original_failure"]){
  const w={source:q.current,driver:q.driver,api:q.current_api,inverse:q.inverse,work:q.author_work,checks:q.author_checks,original_failure:q.stdout}[k];
  ck("index."+k,H.equal(ix[k],w.pin));
 }
 const map=JSON.parse(q.author_map.raw),available=new Set(Object.values(q).map(x=>x.pin.git_blob));
 ck("map.count",map.length===8);ck("map.unique",new Set(map.map(x=>x.path)).size===8);
 for(const x of map)ck("map.pin."+x.path,available.has(x.sha)&&x.type==="blob"&&x.mode==="100644");
 ck("no_native",a.source_execution===false||a.source_execution===0);
 return {schema:"P196_ALLPARITY_REPAIR_FINAL_API_PEER_CHECKS_V1",count:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,checks:rows};
}
