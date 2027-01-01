function checkContact36API(I,H){
 const rows=[],findings=[],eq=(a,b)=>H.canonical(a)===H.canonical(b),same=(a,b)=>!!a&&!!b&&["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
 const ok=(id,v,details)=>{const r={id,pass:!!v};if(details!==undefined)r.details=details;rows.push(r);if(!r.pass)findings.push(r);};
 const deref=(o,p)=>p.reduce((x,k)=>x?.[k],o);
 const omitRef=o=>Object.fromEntries(Object.entries(o).filter(([k])=>k!=="reference"));
 const G=I.base_graph.doc,Q=I.qualification.doc,P=I.actual58.doc,subs=I.sides;
 const fresh=new Map(subs.map(s=>[s.API.doc.subject.module,s]));
 for(const [k,w]of Object.entries({base_graph:I.base_graph,base_owner:I.base_owner,qualification:I.qualification,actual58:I.actual58,adoption34:I.adoption34,current960:I.current960}))ok("base."+k+".whole_identity",same(H.textPin(w.raw),w.pin));
 ok("base.owner_closed",I.base_owner.doc.findings.length===0&&I.base_owner.doc.status==="CLOSED_ALL19_SOURCE_DRIVER_API_AND_CURRENT77_BINDINGS_NATIVE_PENDING");
 ok("base.owner_graph_exact",same(I.base_owner.doc.current_graph,I.base_graph.pin));
 ok("base.saved58_pool_exact",P.providers.length===58&&P.providers.reduce((n,r)=>n+r.object.bytes,0)===38653904);
 ok("base.original34_adoption",same(Q.last_finalized_native_authority.adoption34,I.adoption34.pin));
 ok("base.current960",same(Q.last_finalized_native_authority.current960,I.current960.pin)&&I.current960.doc.count===960);
 ok("base.saved58_authority",same(Q.last_finalized_native_authority.actual58,I.actual58.pin));
 ok("base.qualification_graph",same(Q.base_graph,I.base_graph.pin)&&same(Q.base_owner_qualification,I.base_owner.pin));
 ok("base.qualification_prior_peer",same(Q.previous_pair_peer,I.prior_peer.pin));
 ok("base.measured_diagnostic",same(Q.measured_original36.stdout,I.stdout.pin)&&same(Q.measured_original36.receipt,I.receipt.pin));
 ok("base.original36_adoption_pending",Q.measured_original36.complete_adoption===null&&Q.status==="SOURCE_ONLY_MEASURED_AND_PREVENTIVE_PAIR_CURRENT36_ADOPTION_PENDING");
 const totals={declarations:0,public_types:0,audits:0,private_adapters:0,contracts:0};
 for(const s of subs){
  const tag=s.side,A=s.API.doc,Old=s.prior_API.doc,E=I.derived.find(x=>x.side===tag),S=A.subject,C=s.closure.doc,T=s.types.doc,D=s.declarations.doc,K=s.contracts.doc,ST=s.standard.doc;
  for(const [key,w]of Object.entries({API:s.API,declarations:s.declarations,types:s.types,closure:s.closure,contracts:s.contracts,standard:s.standard}))ok(tag+"."+key+".whole_identity",same(H.textPin(w.raw),w.pin));
  ok(tag+".subject_source_driver",same(S.source,s.source.pin)&&same(S.driver,s.driver.pin)&&S.module===E.module&&S.namespace===E.namespace);
  ok(tag+".whole_source",A.whole_source_utf8===s.source.raw);
  ok(tag+".history_pin",same(A.historical_API,s.prior_API.pin));
  ok(tag+".complete_driver",A.complete_public_type_driver.whole_utf8===s.driver.raw&&same(A.complete_public_type_driver.source,s.driver.pin));
  ok(tag+".prior_driver_preservation",eq(A.complete_public_type_driver,Old.complete_public_type_driver));
  ok(tag+".declaration_document",same(A.declaration_document,s.declarations.pin)&&eq(D.subject,S)&&eq(D.declarations,A.own_declarations));
  ok(tag+".type_document",same(A.public_type_document,s.types.pin)&&eq(T.subject,S)&&eq(T.public_types,A.public_types)&&T.complete_driver_utf8===s.driver.raw&&eq(T.ordered_audits,A.ordered_audits));
  ok(tag+".closure_document",same(A.complete_source_closure.reference,s.closure.pin)&&eq(omitRef(A.complete_source_closure),C));
  ok(tag+".contract_document",same(A.direct_defining_contracts.reference,s.contracts.pin)&&eq(A.direct_defining_contracts.contracts,K.contracts)&&A.direct_defining_contracts.count===K.count);
  ok(tag+".old_complete_contracts_reused",eq(A.direct_defining_contracts,Old.direct_defining_contracts));
  ok(tag+".old_supplier_references_reused",eq(A.whole_supplier_sources,Old.whole_supplier_sources));
  ok(tag+".standard_document",same(A.standard_library_dependencies.reference,s.standard.pin)&&eq(omitRef(A.standard_library_dependencies),ST));
  ok(tag+".standard_prior_two_contracts_literal",eq(ST.contracts.slice(0,2),Old.standard_library_dependencies.contracts));
  ok(tag+".exact_three_standard_contracts",ST.contracts.length===3);
  for(let j=0;j<ST.contracts.length;j++){const c=ST.contracts[j];ok(tag+".standard"+j+".full_saved_source_slice",same(c.source,I.IntOrder.pin)&&I.IntOrder.raw.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);if(c.declaration_identity)ok(tag+".standard"+j+".declaration_identity",same(H.textPin(c.full_declaration),c.declaration_identity));}
  ok(tag+".new_standard_contract",ST.contracts[2].qualified_name==="Int.ofNat_nonneg"&&ST.contracts[2].full_declaration===I.standard_expectation.full_declaration);
  ok(tag+".same_declaration_order",eq(A.own_declarations.map(x=>x.name),E.own_declarations.map(x=>x.name)));
  for(let j=0;j<A.own_declarations.length;j++){
   const d=A.own_declarations[j],e=E.own_declarations[j],fields=["name","qualified_name","visibility","source_start_utf16","source_end_utf16","source_header_start_utf16","source_header_end_utf16","full_header","full_type","full_declaration"];
   const mismatch=fields.filter(k=>!eq(d[k],e[k]));
   ok(tag+".declaration"+j+".derived_current_extent_type_and_body",mismatch.length===0,mismatch);
   ok(tag+".declaration"+j+".current_source_owner",same(d.source,s.source.pin)&&d.module===S.module);
   ok(tag+".declaration"+j+".full_header_identity",same(H.textPin(d.full_header),d.header_identity));
   ok(tag+".declaration"+j+".full_body_identity",same(H.textPin(d.full_declaration),d.declaration_identity));
  }
  for(let j=0;j<A.public_types.length;j++){
   const t=A.public_types[j],e=E.public_types[j],fields=["name","qualified_name","full_header","full_type","full_imported_example","source_start_utf16","source_end_utf16","source_header_start_utf16","source_header_end_utf16","driver_start_utf16","driver_end_utf16"];
   ok(tag+".type"+j+".complete_current_binding",fields.every(k=>eq(t[k],e[k]))&&same(t.source,s.source.pin)&&same(t.driver,s.driver.pin));
   const decl=deref(A,t.api_declaration_locator);ok(tag+".type"+j+".API_declaration_locator",decl?.name===t.name&&decl.full_header===t.full_header&&decl.full_type===t.full_type);
   ok(tag+".type"+j+".literal_driver_example",s.driver.raw.slice(t.driver_start_utf16,t.driver_end_utf16)===t.full_imported_example&&same(H.textPin(t.full_imported_example),t.example_identity));
  }
  ok(tag+".full_audit_order",eq(A.ordered_audits,E.ordered_audits)&&eq(A.public_type_order,Old.public_type_order));
  ok(tag+".three_public_types_and_audits",A.public_types.length===3&&A.ordered_audits.length===3);
  for(let j=0;j<A.literal_private_adapter_copies.length;j++){
   const r=A.literal_private_adapter_copies[j],old=Old.literal_private_adapter_copies[j],d=A.own_declarations.find(x=>x.name===r.name);
   ok(tag+".adapter"+j+".current_local_binding",same(r.local_source,s.source.pin)&&s.source.raw.slice(...r.local_span)===r.full_declaration&&r.full_declaration===d.full_declaration);
   ok(tag+".adapter"+j+".literal_prior_body",r.full_declaration===old.full_declaration&&same(r.declaration_identity,old.declaration_identity));
   if(tag==="actual"){const donor=subs.find(x=>x.side==="original"),dd=deref(donor.API.doc,r.donor.declaration_locator);ok(tag+".adapter"+j+".current_original_donor",same(r.donor.source,donor.source.pin)&&same(r.donor.API,donor.API.pin)&&dd?.full_declaration===r.full_declaration&&donor.source.raw.slice(...r.donor.source_span)===r.full_declaration);}
   else ok(tag+".adapter"+j+".prior_donor_literal",eq(r.donor,old.donor));
  }
  const overlay=Q.subjects.find(x=>x.module===S.module);
  ok(tag+".current_owner_qualification",same(A.current_source_owner_qualification,I.qualification.pin)&&same(overlay.source,s.source.pin)&&same(overlay.driver,s.driver.pin)&&same(overlay.prior_source,s.prior_API.doc.subject.source));
  ok(tag+".exact_whole_inverse_binding",same(A.proof_delta.whole_inverse,s.inverse.pin)&&same(overlay.whole_source_inverse,s.inverse.pin));
  ok(tag+".native_boundary_diagnostic",same(A.original36_boundary.diagnostic,I.stdout.pin)&&same(A.original36_boundary.receipt,I.receipt.pin)&&same(A.original36_boundary.measured_source,subs[0].prior_API.doc.subject.source));
  ok(tag+".native_boundary_no_premature_admission",A.original36_boundary.complete_adoption===null&&A.original36_boundary.status==="ROOT_FINAL_ADOPTION_PENDING_AT_PACKAGING"&&A.original36_boundary.current_source_compiler_invocations===0&&A.original36_boundary.current_type_invocations===0);
  ok(tag+".measured_versus_preventive_status",A.original36_boundary.source_status===(tag==="original"?"PREVIOUS_SOURCE_MEASURED_REJECTED":"PREVIOUS_SOURCE_UNINVOKED"));
  ok(tag+".execution_zero",Object.values(A.execution).every(v=>v===0));
  ok(tag+".source_only_current_review_pending",A.independent_review.status==="FRONTIER_ASSIGNED_CURRENT_PAIR_PEER_PENDING"&&same(A.independent_review.prior_pair_peer,I.prior_peer.pin));
  ok(tag+".closure_root",C.root===S.module&&same(C.qualified58,I.actual58.pin));
  ok(tag+".closure_current_owner",same(C.current_owner_qualification,I.qualification.pin)&&same(C.current_graph_base,I.base_graph.pin)&&same(C.current_graph_owner,I.base_owner.pin));
  ok(tag+".closure_import_edges_unchanged",eq(C.edges,Old.complete_source_closure.edges)&&eq(C.topological_order,Old.complete_source_closure.topological_order));
  const map=new Map(C.modules.map(r=>[r.module,r])),order=new Map(C.topological_order.map((m,j)=>[m,j]));
  ok(tag+".closure_unique_exact_order",map.size===C.modules.length&&eq(C.modules.map(r=>r.module),C.topological_order));
  const derivedEdges=C.modules.flatMap(r=>r.imports.filter(m=>m!=="Std").map(m=>({from:r.module,to:m})));
  ok(tag+".closure_complete_edges",eq(derivedEdges,C.edges));
  let qualCount=0,pendingCount=0,objectBytes=0;
  for(let j=0;j<C.modules.length;j++){
   const r=C.modules[j],base=G.modules.find(g=>g.module===r.module),freshOwner=fresh.get(r.module),expectedSource=freshOwner?.source.pin||base?.source,id=tag+".closure_row"+j;
   ok(id+".current_source_import_identity",!!base&&same(r.source,expectedSource)&&eq(r.imports,base.imports));
   ok(id+".saved_graph_locator",same(r.current_graph_reference?.document,I.base_graph.pin)&&deref(G,r.current_graph_reference?.path||[])?.module===r.module);
   ok(id+".topology",r.imports.every(m=>m==="Std"||(map.has(m)&&order.get(m)<order.get(r.module))));
   if(r.object){qualCount++;objectBytes+=r.object.bytes;const p=P.providers.find(p=>p.module===r.module),old=Old.complete_source_closure.modules.find(q=>q.module===r.module);ok(id+".exact_qualified_source_object_scope",!!p&&same(r.source,p.source)&&same(r.object,p.object)&&same(r.source,old.source)&&same(r.object,old.object)&&eq(r.qualification,base.qualification)&&same(C.current_authority.actual58,I.actual58.pin)&&same(C.current_authority.adoption34,I.adoption34.pin));}
   else {pendingCount++;ok(id+".uncompiled_no_object",r.object===null||r.object===undefined);
    if(freshOwner){const qrow=deref(Q,r.qualification.path);ok(id+".fresh_source_only_qualification",same(r.qualification.document,I.qualification.pin)&&r.qualification.source_only===true&&qrow?.module===r.module&&same(qrow.source,r.source)&&!r.current_source_peer);}
    else if(r.module==="P196.CarrySwitchOriginalFirstReserveLoss")ok(id+".pending_original36_parent",r.status==="ORIGINAL36_PARENT_FINAL_ADOPTION_PENDING_ROOT"&&same(r.author_API,base.author_API));
    else ok(id+".prior_uninvoked_binding",r.status===base.status&&same(r.author_API,base.author_API)&&eq(r.current_source_peer,base.current_source_peer));
   }
  }
  ok(tag+".closure_counts_exact",C.counts.modules===C.modules.length&&C.counts.qualified_providers===qualCount&&C.counts.pending_parent_sources===pendingCount-1&&C.counts.own_uncompiled===1&&C.counts.required_object_bytes===objectBytes&&C.counts.global_qualified_providers===58);
  const visited=new Set(),visit=m=>{if(visited.has(m))return;visited.add(m);for(const x of map.get(m)?.imports||[])if(map.has(x))visit(x);};visit(C.root);ok(tag+".closure_exact_reachable_cone",visited.size===C.modules.length);
  ok(tag+".API_counts_exact",A.counts.complete_declarations===A.own_declarations.length&&A.counts.private_declarations===A.own_declarations.filter(d=>d.visibility==="private").length&&A.counts.public_types===A.public_types.length&&A.counts.ordered_audits===A.ordered_audits.length&&A.counts.direct_defining_contracts===K.contracts.length&&A.counts.whole_project_suppliers===A.whole_supplier_sources.length&&A.counts.modules===C.modules.length&&A.counts.qualified_providers===qualCount&&A.counts.pending_parent_sources===pendingCount-1);
  totals.declarations+=A.own_declarations.length;totals.public_types+=A.public_types.length;totals.audits+=A.ordered_audits.length;totals.private_adapters+=A.literal_private_adapter_copies.length;totals.contracts+=K.contracts.length;
 }
 ok("total.exact_preserved_counts",eq(totals,{declarations:18,public_types:6,audits:6,private_adapters:12,contracts:83}));
 return{schema:"P196_CONTACT36_DISTINCT_API_CHECKS_V1",comparisons:rows.length,findings,rows,totals,verification_boundary:"Current source/API static peer only. Root original36 complete adoption remains pending at author packaging; no new source, provider, driver or endpoint execution."};
}
