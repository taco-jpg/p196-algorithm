function reviewMotifSharedSuppliers(input,H) {
  const checks=[], docs={}, pinEqual=(a,b)=>H.equal(a,b);
  const test=(name,ok)=>checks.push({name,pass:!!ok});
  for(const [name,row] of Object.entries(input.documents)) {
    test("document.bytes."+name,pinEqual(H.textPin(row.raw),row.pin));
    if(name!=="motif_source") docs[name]=JSON.parse(row.raw);
  }
  const C=docs.contracts,S=docs.suppliers,cl=docs.closure;
  const whole=new Map(C.whole_suppliers.map(r=>[r.module,r]));
  test("whole-supplier-count",whole.size===12&&C.whole_suppliers.length===12);
  test("contract-count",C.contracts.length===44&&C.counts.contracts===44);
  test("whole-source-byte-total",C.whole_suppliers.reduce((n,r)=>n+H.textPin(r.full_source_utf8).bytes,0)===C.counts.whole_source_bytes);
  for(const [i,r] of C.whole_suppliers.entries()) {
    test("whole-source."+i,pinEqual(H.textPin(r.full_source_utf8),r.source));
    const cm=cl.modules.find(x=>x.module===r.module),sr=S.rows.find(x=>x.module===r.module);
    test("closure-source."+i,!!cm&&pinEqual(cm.source,r.source)&&cm.full_source_utf8===r.full_source_utf8);
    test("supplier-source."+i,!!sr&&pinEqual(sr.source,r.source));
    const imports=[...r.full_source_utf8.matchAll(/^import\s+([^\n\r]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));
    test("source-imports."+i,H.equal(imports,r.imports)&&H.equal(imports,cm.imports));
    test("provider-object."+i,!!cm.object&&pinEqual(cm.object,sr.object)&&sr.scope_preserved===true);
  }
  const names=new Set();
  for(const [i,r] of C.contracts.entries()) {
    const w=whole.get(r.module),cm=cl.modules[r.qualification.closure_module_index];
    test("contract-index."+i,r.index===i);
    test("contract-owner."+i,!!w&&pinEqual(w.source,r.source));
    test("contract-extent."+i,Number.isInteger(r.source_start_utf16)&&Number.isInteger(r.source_end_utf16)&&r.source_end_utf16>r.source_start_utf16&&w.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
    test("contract-header."+i,r.full_header.length>0&&r.full_declaration.startsWith(r.full_header));
    test("contract-header-pin."+i,pinEqual(H.textPin(r.full_header),r.header_identity));
    test("contract-body-pin."+i,pinEqual(H.textPin(r.full_declaration),r.declaration_identity));
    test("contract-qualified-name."+i,r.qualified_name===r.namespace+"."+r.name&&!names.has(r.qualified_name));
    names.add(r.qualified_name);
    test("contract-qualification."+i,!!cm&&cm.module===r.module&&pinEqual(cm.source,r.source)&&cm.status===r.qualification.status&&pinEqual(r.qualification.source,r.source));
    test("contract-visibility."+i,r.private===(r.visibility==="private"));
  }
  test("required-provider-count",S.rows.length===12&&S.counts.required===12);
  const resolve=(d,p)=>p.reduce((v,k)=>v[k],d);
  let within=0,additional=0;
  for(const [i,r] of S.rows.entries()) {
    const loc=r.current_qualification;
    const originalLoc=r.original_scope;
    if(loc.document.git_blob===input.documents.actual94.pin.git_blob) {
      within++;
      const row=resolve(docs.actual94,loc.path), now=resolve(docs.actual98,loc.path);
      test("current94-owner."+i,row.module===r.module&&pinEqual(row.source,r.source)&&pinEqual(row.object,r.object));
      test("current98-preserves-whole-provider."+i,H.equal(row,now));
      test("original-scope-preserved."+i,r.scope_preserved===true&&!!originalLoc.document&&Array.isArray(originalLoc.path));
    } else {
      additional++;
      const row=resolve(docs.old5_readback,loc.path);
      test("additional-readback-document."+i,pinEqual(loc.document,input.documents.old5_readback.pin));
      test("additional-readback-owner."+i,row.module===r.module&&pinEqual(row.source,r.source)&&pinEqual(row.pin,r.object)&&row.whole_bytes_read===true);
      const qIndex=loc.path[1],q=docs["qualification_"+qIndex];
      test("original-qualification-locator."+i,pinEqual(row.qualification,input.documents["qualification_"+qIndex].pin)&&pinEqual(originalLoc.document,row.qualification)&&originalLoc.path.length===0);
      test("original-source-acceptance."+i,q.module===r.module&&q.status==="PASS"&&q.usable_fresh_object===true&&pinEqual(q.source,r.source)&&q.original.status==="PASS"&&q.original.exit_code===0&&q.original.adoptable_object===true);
      test("original-object-identity."+i,pinEqual(q.original.candidate_object,r.object)&&pinEqual(q.original.source,r.source));
      if(qIndex===1) {
        test("input-original-scope-only."+i,q.imported_type_audit===undefined&&q.fresh_receipt_scope==="NEW_ISOLATED_CACHE_BUILD_NOT_HISTORICAL_OBJECT_REPLAY");
      } else test("retained-original-type-scope."+i,q.imported_type_audit.status==="PASS"&&q.imported_type_audit.exit_code===0);
    }
  }
  test("current-versus-additional-partition",within===7&&additional===5&&S.counts.within_current94===7&&S.counts.additional_exact_old_objects===5);
  test("old-five-physical-readback",docs.old5_readback.status==="ALL_FIVE_ORIGINAL_OBJECTS_WHOLE_BYTE_MATCH"&&docs.old5_readback.object_count===5&&docs.old5_readback.total_object_bytes===3160624);
  test("old-five-no-new-math",docs.old5_readback.prior_provider_recompilations===0&&docs.old5_readback.old_original_endpoint_requests===0&&docs.old5_readback.new_mathematical_admissions===0);
  test("native3-prior94-literal",H.equal(docs.actual98.providers.slice(0,94),docs.actual94.providers));
  test("native3-counts",docs.actual98.providers.length===98&&docs.actual98.counts.total_object_bytes===54315488);
  test("native3-exact-adoption",pinEqual(docs.actual98.adoption,input.documents.native3_adoption.pin)&&docs.native3_adoption.provider_count_after_admission===98&&docs.native3_adoption.findings.length===0);
  const mods=new Map(cl.modules.map(r=>[r.module,r])),ord=cl.topological_order;
  test("closure-module-uniqueness",mods.size===cl.modules.length);
  test("closure-order-members",ord.length===mods.size&&new Set(ord).size===mods.size&&ord.every(n=>mods.has(n)));
  const actualEdges=cl.modules.flatMap(r=>r.imports.filter(n=>mods.has(n)).map(n=>({from:r.module,to:n})));
  const sortEdges=a=>a.map(r=>r.from+" -> "+r.to).sort();
  test("closure-exact-project-edges",H.equal(sortEdges(actualEdges),sortEdges(cl.edges)));
  for(const [i,e] of cl.edges.entries()) test("closure-dependency-before-importer."+i,ord.indexOf(e.to)<ord.indexOf(e.from));
  const donor=docs.donor, donorMap=new Map(donor.donor_whole_sources.map(r=>[r.module,r]));
  for(const [i,r] of donor.donor_whole_sources.entries()) test("donor-whole-source."+i,pinEqual(H.textPin(r.full_source_utf8),r.source));
  for(const [i,r] of donor.reused.entries()) {
    const w=donorMap.get(r.donor_module),d=docs.motif_decls.declarations.find(x=>x.name===r.current_name);
    test("donor-exact-original."+i,!!w&&pinEqual(w.source,r.donor_source)&&w.full_source_utf8.slice(r.donor_start_utf16,r.donor_end_utf16)===r.donor_complete_declaration);
    test("donor-exact-current."+i,!!d&&d.full_declaration===r.current_complete_declaration);
    if(r.mode==="LITERAL_PRIVATE_ADAPTER_COPY") test("donor-literal-copy."+i,r.donor_complete_declaration===r.current_complete_declaration);
  }
  return {schema:"P196_MOTIF_SHARED_SUPPLIER_PEER_CHECKS_V1",scope:"Shared exact historical supplier and donor joins only; held motif subject is not released.",comparisons:checks.length,findings:checks.filter(r=>!r.pass),checks,source_invocations:0,provider_invocations:0,actual_observer_invocations:0,original_endpoint_requests:0};
}
