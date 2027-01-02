function checkProductiveEscape39Repair(I,H){
 const checks=[],pc=new Map();const pin=s=>{if(!pc.has(s))pc.set(s,H.textPin(s));return pc.get(s);};
 const ck=(name,ok)=>checks.push({name,ok:ok===true}),eq=(name,a,b)=>ck(name,H.equal(a,b));
 const A=I.subject,S=I.source.full_utf8,D=I.driver.full_utf8,N=I.docs,O=I.old_docs,G=N.CLOSURE,Q=N.QUALIFICATION,T=N.TYPES,C=N.CONTRACTS,K=N.SDK;
 const imports=s=>[...H.maskLean(s).matchAll(/^\s*import\s+([A-Za-z0-9_.]+)/gm)].map(x=>x[1]);
 const audits=s=>[...s.matchAll(/^#print axioms ([A-Za-z0-9_.]+)$/gm)].map(x=>x[1]);
 eq("source.identity",pin(S),A.source);eq("driver.identity",pin(D),A.driver);
 eq("source.imports",imports(S),["P196.OriginalMotifScalarReturnedBirthSign","P196.OriginalMotifScalarAliasLanguage"]);
 eq("driver.imports",imports(D),[A.module]);ck("source.proof_gate",!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|constant)\b/m.test(S+D));
 for(const [n,o]of Object.entries(N))eq("document."+n+".pin",pin(JSON.stringify(o,null,2)+"\n"),I.document_pins[n]);
 const inv=I.source_inverse;eq("inverse.pin",pin(JSON.stringify(inv,null,2)+"\n"),I.source_inverse_pin);
 eq("inverse.before",pin(inv.full_before_utf8),inv.before);eq("inverse.after",pin(inv.full_after_utf8),inv.after);
 eq("inverse.current",inv.full_after_utf8,S);eq("inverse.old_source",inv.before,I.old_API.subject.source);
 eq("inverse.region_count",inv.regions.length,1);
 let forward=inv.full_before_utf8,back=S;
 for(const r of inv.regions){eq("inverse.region.before",forward.slice(r.offset_utf16,r.offset_utf16+r.before.length),r.before);forward=forward.slice(0,r.offset_utf16)+r.after+forward.slice(r.offset_utf16+r.before.length);}
 for(const r of inv.regions.slice().reverse()){eq("inverse.region.after",back.slice(r.offset_utf16,r.offset_utf16+r.after.length),r.after);back=back.slice(0,r.offset_utf16)+r.before+back.slice(r.offset_utf16+r.after.length);}
 eq("inverse.forward",forward,S);eq("inverse.backward",back,inv.full_before_utf8);
 eq("inverse.exact_before",inv.regions[0].before,"        refine ⟨c, hc, ?_⟩");
 eq("inverse.exact_after",inv.regions[0].after,"        refine ⟨c, rfl, ?_⟩");
 eq("diagnostic.pin",pin(I.diagnostic.full_utf8),I.diagnostic.pin);
 eq("diagnostic.inverse",I.diagnostic.pin,inv.actual_diagnostic);
 ck("diagnostic.expected_reflexivity",I.diagnostic.full_utf8.includes("some c = some c"));
 eq("driver.literal",D,I.old_API.subject.full_driver_utf8);
 const ds=H.contractDeclarations(S),oldDs=H.contractDeclarations(inv.full_before_utf8);
 eq("declarations.count",ds.length,2);eq("declarations.private",ds.filter(d=>d.private).length,1);
 eq("declarations.full_source",N.DECLARATIONS.full_source_utf8,S);
 for(let i=0;i<ds.length;i++){const a=N.DECLARATIONS.declarations[i],b=ds[i],k="declaration."+i;
 eq(k+".name",a.name,b.name);eq(k+".source",a.source,A.source);eq(k+".header",a.full_header,b.full_header);eq(k+".body",a.full_declaration,b.full_declaration);
 eq(k+".headers_literal",b.full_header,oldDs[i].full_header);
 eq(k+".slice",S.slice(a.source_start_utf16,a.source_end_utf16),a.full_declaration);
 eq(k+".start_byte",H.utf8(S.slice(0,a.source_start_utf16)).length,a.source_start_byte);eq(k+".end_byte",H.utf8(S.slice(0,a.source_end_utf16)).length,a.source_end_byte);
 eq(k+".header_pin",pin(a.full_header),a.header_identity);eq(k+".body_pin",pin(a.full_declaration),a.declaration_identity);}
 eq("private_helper.literal",ds[0].full_declaration,oldDs[0].full_declaration);
 eq("types.count",T.types.length,1);eq("types.driver",T.full_driver_utf8,D);
 for(const t of T.types){const d=ds.find(x=>x.name===t.name),old=O.TYPES.types.find(x=>x.name===t.name),k="type."+t.name;
 eq(k+".source",t.source,A.source);eq(k+".header",t.complete_source_type,d.full_header);
 eq(k+".header_slice",S.slice(t.source_start_utf16,t.source_end_utf16),t.complete_source_type);
 eq(k+".start_byte",H.utf8(S.slice(0,t.source_start_utf16)).length,t.source_start_byte);eq(k+".end_byte",H.utf8(S.slice(0,t.source_end_utf16)).length,t.source_end_byte);
 eq(k+".imported_type",t.complete_imported_type,H.typeFromHeader(d.full_header));
 for(const field of ["complete_source_type","complete_imported_type","complete_imported_example","type_identity","example_identity","axiom_audit","callee_arguments"])eq(k+".literal."+field,t[field],old[field]);
 eq(k+".driver_slice",D.slice(t.driver_start_utf16,t.driver_end_utf16),t.complete_imported_example);
 eq(k+".type_pin",pin(t.complete_imported_type),t.type_identity);eq(k+".example_pin",pin(t.complete_imported_example),t.example_identity);}
 eq("audits.source_driver",audits(S),audits(D));eq("audits.types",audits(S),T.ordered_axiom_audits);eq("audits.old",T.ordered_axiom_audits,O.TYPES.ordered_axiom_audits);
 eq("contracts.literal",C.contracts,O.CONTRACTS.contracts);eq("contracts.whole_owners_literal",C.whole_sources,O.CONTRACTS.whole_sources);
 eq("SDK.contracts_literal",K.contracts,O.SDK.contracts);eq("SDK.owners_literal",K.whole_sources,O.SDK.whole_sources);
 for(const [kind,rows,whole]of [["project",C.contracts,C.whole_sources],["SDK",K.contracts,K.whole_sources]]){
 const owners=new Map(whole.map(x=>[x.module,x]));
 for(const c of rows){const w=owners.get(c.module),k=kind+"."+c.qualified_name;ck(k+".owner",!!w);if(!w)continue;
 eq(k+".owner_pin",pin(w.full_source_utf8),w.source);eq(k+".source",c.source,w.source);
 eq(k+".slice",w.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);
 eq(k+".start_byte",H.utf8(w.full_source_utf8.slice(0,c.source_start_utf16)).length,c.source_start_byte);
 eq(k+".end_byte",H.utf8(w.full_source_utf8.slice(0,c.source_end_utf16)).length,c.source_end_byte);
 ck(k+".header_prefix",c.full_declaration.startsWith(c.full_header));eq(k+".header_pin",pin(c.full_header),c.header_identity);eq(k+".body_pin",pin(c.full_declaration),c.declaration_identity);
 if(kind==="SDK")ck(k+".official_4_19",w.official_url.includes("/v4.19.0/"));else ck(k+".public",!c.private);}}
 for(const b of K.generated_declaration_bindings){const c=K.contracts[b.contract_index],k="SDK.generated."+b.name;ck(k+".row",!!c);if(!c)continue;eq(k+".owner",b.owner,c.qualified_name);eq(k+".source",b.source,c.source);eq(k+".header",b.owner_header,c.full_header);}
 eq("SDK.generated_literal",K.generated_declaration_bindings,O.SDK.generated_declaration_bindings);
 eq("closure.root",G.root,A.module);eq("closure.count",G.nodes.length,42);eq("closure.qualified",G.counts.qualified_parents,40);eq("closure.pending",G.counts.pending_parents,1);
 const nodeMap=new Map(G.nodes.map(x=>[x.module,x])),order=G.topological_order;
 eq("closure.order",order,G.nodes.map(x=>x.module));
 for(const n of G.nodes){const k="closure."+n.module,old=O.CLOSURE.nodes.find(x=>x.module===n.module);
 eq(k+".source_pin",pin(n.full_source_utf8),n.source);eq(k+".imports",imports(n.full_source_utf8),n.imports);
 for(const imp of n.imports){if(nodeMap.has(imp))ck(k+".topological."+imp,order.indexOf(imp)<order.indexOf(n.module));else ck(k+".standard."+imp,["Std","Lean.Elab.Tactic.Omega"].includes(imp));}
 if(n.module===A.module){eq(k+".own_source",n.source,A.source);eq(k+".own_body",n.full_source_utf8,S);eq(k+".own_object",n.object,null);}else eq(k+".literal_import",n,old);}
 eq("closure.edges_literal",G.edges,O.CLOSURE.edges);eq("closure.standard_literal",G.standard_edges,O.CLOSURE.standard_edges);
 eq("qualification.qualified_literal",Q.qualified_imports,O.QUALIFICATION.qualified_imports);
 eq("qualification.pending_literal",Q.pending_imports,O.QUALIFICATION.pending_imports);
 const table=JSON.parse(I.providers.full_utf8);eq("providers.pin",pin(I.providers.full_utf8),I.providers.pin);eq("providers.count",table.providers.length,203);
 eq("current203.pin",pin(JSON.stringify(I.current203,null,2)+"\n"),I.current203_pin);
 eq("current203.authority",I.current203.current_authority.providers,I.providers.pin);
 eq("current203.count",I.current203.qualified_imports.length,40);
 for(const q of I.current203.qualified_imports){const k="current203."+q.module,i=q.qualification.provider_index,p=table.providers[i],old=Q.qualified_imports.find(x=>x.module===q.module);
 eq(k+".path",q.qualification.path,["providers",i]);eq(k+".authority",q.qualification.document,I.providers.pin);eq(k+".module",p.module,q.module);
 eq(k+".row",q.complete_provider_record,p);eq(k+".retained_row",old.complete_provider_record,p);eq(k+".source",q.source,p.source);eq(k+".object",q.object,p.object);}
 const parent=Q.pending_imports[0],pa=I.parent_API,pp=I.parent_peer;
 eq("parent.API_pin",pin(JSON.stringify(pa,null,2)+"\n"),parent.API);eq("parent.peer_pin",pin(JSON.stringify(pp,null,2)+"\n"),parent.peer);
 eq("parent.source",pa.subject.source,parent.source);eq("parent.driver",pa.subject.driver,parent.driver);
 eq("parent.peer_source",pp.subject.source,parent.source);eq("parent.peer_driver",pp.subject.driver,parent.driver);eq("parent.peer_API",pp.subject.API||pp.API,parent.API);
 eq("parent.object_pending",parent.object,null);
 eq("reuse.literal",N.REUSE.literal_private_adapters,[]);eq("reuse.direct_uses",N.REUSE.direct_public_uses,O.REUSE.direct_public_uses);eq("reuse.private",N.REUSE.new_private_helpers,O.REUSE.new_private_helpers);
 eq("addition.before",N.ADDITION.before.source_utf8,inv.full_before_utf8);eq("addition.after",N.ADDITION.after.source_utf8,S);eq("addition.driver_before",N.ADDITION.before.driver_utf8,D);eq("addition.driver_after",N.ADDITION.after.driver_utf8,D);
 eq("work.rejected_old",N.WORK.old_source_status,"REJECTED_CONSUMED_NATIVE39");eq("work.fresh",N.WORK.new_source_status,"SOURCE_ONLY_UNCOMPILED");
 for(const k of ["native_invocations","source_compiler_invocations","imported_driver_invocations","grid_evaluations","original_endpoint_requests","ref_mutations"])eq("work.no_execution."+k,N.WORK.execution[k],0);
 const findings=checks.filter(x=>!x.ok);return{schema:"P196_PRODUCTIVE_ESCAPE_NATIVE39_REPAIR_STATIC_CHECKS_V1",subject:A,comparisons:checks.length,findings,checks,scope:"Pure immutable source/type/metadata checks; no Lean execution, mathematical qualification or external endpoint call."};
}
