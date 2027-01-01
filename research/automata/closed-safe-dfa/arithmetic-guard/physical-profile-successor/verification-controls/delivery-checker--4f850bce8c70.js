function reviewRepairDelivery(I,H) {
  const checks=[],test=(name,pass,detail)=>checks.push({name,pass:!!pass,...(pass||detail===undefined?{}:{detail})});
  const eq=H.equal,pin=x=>({git_blob:x?.git_blob,bytes:x?.bytes,sha256:x?.sha256});
  const samePin=(a,b)=>eq(pin(a),pin(b));
  const doc=n=>JSON.parse(I[n].raw),at=(x,path)=>path.reduce((o,k)=>o?.[k],x);
  const A=doc("api"),X=doc("index"),T=doc("types"),C=doc("closure"),D=doc("contracts"),R=doc("readiness"),N=doc("adoption"),P=doc("prior_plan"),OldT=doc("prior_types");
  const S=I.source.raw,V=I.driver.raw,ns=A.subject.namespace,m=A.subject.module;
  for(const [k,w] of Object.entries(I).filter(([k,w])=>w&&typeof w.raw==="string"&&w.pin))test("input."+k+".identity",samePin(H.textPin(w.raw),w.pin));
  test("api.subject.source",samePin(A.subject.source,I.source.pin));
  test("api.subject.driver",samePin(A.subject.driver,I.driver.pin));
  test("api.full_source",A.full_source_utf8===S);
  test("api.full_driver",A.full_driver_utf8===V);
  test("api.status.source_only",A.status==="MEASURED_THREE_BODY_REPAIR_SOURCE_ONLY_UNCOMPILED");
  test("api.execution.zero",Object.values(A.execution).every(n=>n===0));
  test("api.counts",eq(A.counts,{declarations:15,definitions:5,proofs:10,private_proofs:6,changed_bodies:3,unchanged_other_declarations:12,public_types:9,audits:4,current_modules:33,actual_providers:32,pending_providers:0}));
  for(const [field,name] of [["current_closure","closure"],["defining_contracts","contracts"],["full_public_type_packet","types"],["whole_inverse","inverse"]])test("api.pin."+field,samePin(A[field],I[name].pin));
  for(const [field,name] of [["api","api"],["full_types","types"],["closure","closure"],["defining_contracts","contracts"],["readiness","readiness"],["whole_inverse","inverse"],["original_stdout","stdout"],["original_receipt","receipt"],["actual28_adoption","adoption"]])test("index.pin."+field,samePin(X[field],I[name].pin));
  test("index.subject",eq(X.subject,A.subject));
  test("index.counts",eq(X.counts,A.counts));
  test("api.public_type_rows",eq(A.public_types,T.rows));
  test("types.module_source_driver",T.module===m&&samePin(T.source,I.source.pin)&&samePin(T.driver,I.driver.pin));
  test("types.full_driver",T.full_driver===V);
  test("types.counts",eq(T.counts,{types:9,audits:4}));
  const expectedNames=["markedPattern","targetMarked","targetPattern","targetCenter","targetProfile","marked_get","marked_fits","original_center_option","original_successor_rank","original_realized_profile_successor","coordinate_cofinal_unique","fits_cofinal_unique","joint_target_same_word","joint_actual_target_is_successor","joint_actual_profiles_rank_nonincrease"];
  test("declarations.order",eq(A.complete_declarations.map(d=>d.name),expectedNames));
  for(const [i,d] of A.complete_declarations.entries()) {
    const label="declaration."+i+"."+d.name;
    test(label+".source",d.module===m&&samePin(d.source,I.source.pin));
    test(label+".extent",S.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
    test(label+".header",d.full_declaration.startsWith(d.full_header)&&S.slice(d.source_start_utf16,d.source_start_utf16+d.full_header.length)===d.full_header);
    test(label+".header_identity",samePin(H.textPin(d.full_header),d.header_identity));
    test(label+".declaration_identity",samePin(H.textPin(d.full_declaration),d.declaration_identity));
    test(label+".qualified_name",d.qualified_name===ns+"."+d.name);
    test(label+".public_type",d.visibility!=="public"||T.rows.some(t=>t.source_declaration_name===d.name));
  }
  const old=OldT.rows.filter(t=>t.module===m),publicDecls=A.complete_declarations.filter(d=>d.visibility==="public");
  test("types.complete_public_set",eq(T.rows.map(t=>t.source_declaration_name),publicDecls.map(d=>d.name)));
  test("types.historical_count",old.length===9);
  for(const [i,t] of T.rows.entries()) {
    const label="type."+i+"."+t.source_declaration_name,d=at(A,t.source_declaration_path),o=old.find(o=>o.qualified_name===t.qualified_name);
    test(label+".owner",samePin(t.source,I.source.pin)&&samePin(t.driver,I.driver.pin)&&t.module===m&&t.namespace===ns);
    test(label+".decl_path",d?.name===t.source_declaration_name&&d.full_declaration===t.complete_source_declaration);
    test(label+".header",d?.full_header===t.complete_source_header&&S.slice(t.source_header_start_utf16,t.source_header_end_utf16)===t.complete_source_header);
    test(label+".header_identity",samePin(H.textPin(t.complete_source_header),t.source_header_identity));
    test(label+".example_extent",V.slice(t.driver_example_start_utf16,t.driver_example_end_utf16)===t.complete_imported_example);
    test(label+".example_identity",samePin(H.textPin(t.complete_imported_example),t.imported_example_identity));
    test(label+".example_constant",t.complete_imported_example.endsWith("@"+t.qualified_name));
    test(label+".historical_header",o?.complete_source_header===t.complete_source_header);
    test(label+".historical_full_type",o?.complete_source_type===t.complete_source_type);
    test(label+".historical_example",o?.complete_imported_example===t.complete_imported_example);
    test(label+".full_type_structure",d?.full_type.replace(/\s+/g," ").trim()===t.complete_source_type.replace(/\s+/g," ").trim());
  }
  const cmds=raw=>[...raw.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1].trim());
  const qualified=cmds(S).map(x=>x.startsWith(ns+".")?x:ns+"."+x);
  test("audits.source_literal",eq(cmds(S),A.ordered_source_audits));
  test("audits.driver_literal",eq(cmds(V),A.ordered_driver_audits));
  test("audits.qualified",eq(qualified,A.ordered_qualified_audits));
  test("audits.count",qualified.length===4&&cmds(V).length===4);
  test("audits.source_driver_names",eq(qualified,cmds(V).map(x=>x.startsWith(ns+".")?x:ns+"."+x)));
  test("failure.root_adoption",samePin(A.original_failure.adoption,I.adoption.pin));
  const failed=N.rejected_sources.find(x=>x.module===m);
  test("failure.exact_original_row",eq(A.original_failure.record,failed));
  test("failure.source_consumed_rejected",failed?.source?.git_blob==="b480013c9774dd254bd47d6d0a0a0ed58090aedc"&&failed.status==="REJECTED");
  test("failure.stdout",samePin(A.original_failure.stdout,I.stdout.pin)&&samePin(failed?.evidence?.source_stdout,I.stdout.pin));
  test("failure.receipt",samePin(A.original_failure.receipt,I.receipt.pin)&&samePin(failed?.evidence?.source_receipt,I.receipt.pin));
  test("failure.driver_unentered",A.original_failure.driver_status==="EXPLICITLY_NOT_ENTERED");
  test("adoption.exact_partition",N.status==="EXACT_ORIGINAL_PARTITION_ADOPTED"&&N.source_and_type_admissions.length===1&&N.rejected_sources.length===1&&N.uninvoked.length===4);
  test("adoption.no_provider_replay",N.provider_recompilations===0&&N.new_external_archive_acquisitions===0);
  test("adoption.closed_observer_peer",N.observer_peer.git_blob==="89900bf6005b92bf75c8070f8de16bdff273cc15");
  test("closure.counts",eq(C.counts,{modules:33,qualified_providers:32,pending_providers:0,own_uncompiled:1}));
  test("closure.root_authority",samePin(C.current_native_authority,I.adoption.pin));
  test("closure.own",C.own.module===m&&samePin(C.own.source,I.source.pin)&&C.own.full_source===S&&C.own.status==="UNCOMPILED_FRESH_SOURCE");
  const prior=[...P.providers,P.adopted_guard25.provider,P.adopted_guard26.provider,P.adopted_guard27.provider],rows=[...C.providers,C.own],mods=new Map(rows.map(p=>[p.module,p]));
  const imports=raw=>[...raw.matchAll(/^\s*import\s+([^\n]+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));
  test("closure.unique_modules",mods.size===33&&C.providers.length===32);
  test("closure.order",eq(C.module_order,rows.map(p=>p.module)));
  test("closure.own_imports",eq(imports(S),C.own.imports));
  const pos=new Map(C.module_order.map((v,i)=>[v,i]));
  for(const [i,p] of rows.entries()) {
    const label="module."+i+"."+p.module;
    test(label+".full_source_hash",samePin(H.textPin(p.full_source),p.source));
    test(label+".literal_imports",eq(imports(p.full_source),p.imports));
    test(label+".imports_present",p.imports.every(x=>x==="Std"||mods.has(x)));
    test(label+".topological",p.imports.every(x=>x==="Std"||pos.get(x)<i));
  }
  const visited=new Set();function visit(name){if(name==="Std"||visited.has(name))return;visited.add(name);for(const x of mods.get(name)?.imports||[])visit(x);}visit(m);
  test("closure.exact_reachable_cone",visited.size===33&&C.module_order.every(x=>visited.has(x)));
  for(const [i,p] of C.providers.entries()) {
    const label="provider."+i+"."+p.module,old=prior.find(x=>x.module===p.module),fresh=N.source_and_type_admissions.find(x=>x.module===p.module);
    test(label+".existing_qualification",!!old||!!fresh);
    test(label+".source_object",samePin(p.source,(old||fresh)?.source)&&samePin(p.object,(old||fresh)?.object));
    test(label+".prior_imports",!old||eq(p.imports,old.imports));
    test(label+".original_scope",old?p.kind===old.kind:p.kind==="ORIGINAL_GUARD28_SOURCE_AND_IMPORTED_TYPES_PASS"&&fresh?.status==="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS");
    test(label+".no_new_type_credit",p.new_full_type_credit===0);
    const qw=I.authority_documents[p.qualification.document.git_blob],qdoc=qw?JSON.parse(qw.raw):null,qr=qdoc?at(qdoc,p.qualification.path):null;
    test(label+".qualification_document",!!qw&&samePin(qw.pin,p.qualification.document));
    test(label+".qualification_row",qr?.module===p.module&&samePin(qr.source,p.source)&&samePin(qr.object,p.object));
    test(label+".qualified_status",qr?.status==="RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT"||qr?.status==="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS");
    test(label+".retained_scope_or_pass",qr?.status==="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS"||(qr?.original_qualification_scope_unchanged===true&&qr?.new_full_public_type_credit===0));
  }
  for(const [sha,w] of Object.entries(I.authority_documents))test("authority_document."+sha+".identity",samePin(H.textPin(w.raw),w.pin)&&sha===w.pin.git_blob);
  test("contracts.count",D.contracts.length===114);
  for(const [i,c] of D.contracts.entries()) {
    const p=mods.get(c.owner_module),label="contract."+i+"."+c.name;
    test(label+".owner",!!p&&samePin(c.owner_identity,p.source));
    test(label+".extent",p?.full_source.slice(c.start_utf16,c.end_utf16)===c.exact_text);
    test(label+".identity",samePin(H.textPin(c.exact_text),c.declaration_identity));
  }
  test("contracts.standard_historical_scope",D.standard_contracts_retained_by_exact_historical_locator.count===95&&eq(D.standard_contracts_retained_by_exact_historical_locator.path,["exact_standard_contracts"])&&D.standard_contracts_retained_by_exact_historical_locator.document.git_blob==="a6d6858b1911a5c318b819bc6ccc6f0fd1a7d1da");
  test("readiness.subject",R.selected.module===m&&samePin(R.selected.source,I.source.pin)&&samePin(R.selected.driver,I.driver.pin)&&R.selected.status==="SOURCE_ONLY_UNCOMPILED");
  test("readiness.counts",eq(R.counts,{qualified_providers:32,uncompiled_subjects:1,modules:33}));
  test("readiness.root_authority",samePin(R.current_root_adoption,I.adoption.pin));
  test("readiness.no_admission",R.source_admission_requested===false&&R.original_failed_source_reentry_allowed===false&&R.current_peer_pending===true);
  test("readiness.provider_count",R.providers.length===32);
  for(const [i,p] of R.providers.entries()){const q=C.providers[i];test("readiness.provider."+i,eq(p,((({module,source,object,imports,status,qualification,new_full_type_credit})=>({module,source,object,imports,status,qualification,new_full_type_credit}))(q))));}
  const M=doc("map"),AP=doc("append"),entries=[...M.entries,...AP.entries];
  test("delivery.count",M.entries.length===15&&AP.entries.length===3&&entries.length===18);
  test("delivery.unique_paths",new Set(entries.map(e=>e.path)).size===18);
  test("delivery.no_active_source_or_activation",entries.every(e=>!e.path.endsWith(".lean")&&!e.path.endsWith("/ACTIVATE.json")));
  test("delivery.append_base",samePin(AP.main_map,I.map.pin));
  for(const [i,e] of entries.entries()){
    const w=I.delivery_leaves[e.sha],ex={git_blob:e.sha,bytes:e.bytes,sha256:e.sha256};
    test("delivery."+i+".pin",!!w&&samePin(w.pin,ex)&&w.readback===true);
    test("delivery."+i+".body",!!w&&samePin(H.textPin(w.raw),ex));
  }
  const author=doc("author_checks");
  test("author.checks.count",author.comparisons===685&&Array.isArray(author.findings)&&author.findings.length===0);
  test("author.checks.reference",samePin(A.static.checks,I.author_checks.pin));
  return {schema:"P196_ORIGINAL_PROFILE_REPAIR_DISTINCT_DELIVERY_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass).length,checks,counts:{declarations:15,public_types:9,audits:4,contracts:114,modules:33,qualified_providers:32,author_placements:18},execution:{subject:0,driver:0,provider:0,native:0,original_endpoints:0,ref:0}};
}