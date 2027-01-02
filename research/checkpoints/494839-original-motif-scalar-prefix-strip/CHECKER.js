function checkScalarPrefixStrip(I,H){
 const checks=[],pinCache=new Map();const pin=s=>{if(!pinCache.has(s))pinCache.set(s,H.textPin(s));return pinCache.get(s);};
 const ck=(name,ok)=>checks.push({name,ok:ok===true}),eq=(name,a,b)=>ck(name,H.equal(a,b));
 const S=I.source.full_utf8,D=I.driver.full_utf8,A=I.subject,C=I.docs.CONTRACTS,K=I.docs.SDK,G=I.docs.CLOSURE,Q=I.docs.QUALIFICATION,R=I.docs.REUSE,T=I.docs.TYPES;
 const imports=s=>[...H.maskLean(s).matchAll(/^\s*import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);
 const audits=s=>[...s.matchAll(/^#print axioms ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]);
 eq("source.identity",pin(S),A.source);eq("driver.identity",pin(D),A.driver);
 eq("source.imports",imports(S),["P196.OriginalMotifScalarTwoPrefixObstruction","P196.OriginalMotifSquare"]);
 eq("driver.imports",imports(D),[A.module]);
 ck("source.proof_gate",!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|constant)\b/m.test(S+D));
 for(const [n,o] of Object.entries(I.docs))eq("document."+n+".identity",pin(JSON.stringify(o,null,2)+"\n"),I.document_pins[n]);
 const own=H.contractDeclarations(S),decls=I.docs.DECLARATIONS.declarations;
 eq("declarations.count",own.length,18);eq("declarations.private",own.filter(d=>d.private).length,13);
 eq("declarations.full_source",I.docs.DECLARATIONS.full_source_utf8,S);
 for(let j=0;j<decls.length;j++){const a=decls[j],b=own[j],k="declaration."+j;
 eq(k+".name",a.name,b.name);eq(k+".source",a.source,A.source);eq(k+".header",a.full_header,b.full_header);eq(k+".body",a.full_declaration,b.full_declaration);
 eq(k+".slice",S.slice(a.source_start_utf16,a.source_end_utf16),a.full_declaration);
 eq(k+".start_byte",H.utf8(S.slice(0,a.source_start_utf16)).length,a.source_start_byte);eq(k+".end_byte",H.utf8(S.slice(0,a.source_end_utf16)).length,a.source_end_byte);
 eq(k+".header_pin",pin(a.full_header),a.header_identity);eq(k+".body_pin",pin(a.full_declaration),a.declaration_identity);}
 eq("types.count",T.types.length,5);eq("types.full_driver",T.full_driver_utf8,D);
 const publicDecls=decls.filter(d=>!d.private);
 for(let j=0;j<T.types.length;j++){const t=T.types[j],d=publicDecls[j],k="type."+j;
 eq(k+".source",t.source,A.source);eq(k+".name",t.name,d.name);eq(k+".header",t.complete_source_type,d.full_header);
 eq(k+".source_slice",S.slice(t.source_start_utf16,t.source_end_utf16),t.complete_source_type);
 eq(k+".start_byte",H.utf8(S.slice(0,t.source_start_utf16)).length,t.source_start_byte);eq(k+".end_byte",H.utf8(S.slice(0,t.source_end_utf16)).length,t.source_end_byte);
 eq(k+".complete_type",t.complete_imported_type,H.typeFromHeader(d.full_header));
 eq(k+".example",t.complete_imported_example,"example : "+t.complete_imported_type+" :=\n  @"+t.qualified_name+"\n");
 eq(k+".driver_slice",D.slice(t.driver_start_utf16,t.driver_end_utf16),t.complete_imported_example);
 eq(k+".type_pin",pin(t.complete_imported_type),t.type_identity);eq(k+".example_pin",pin(t.complete_imported_example),t.example_identity);}
 eq("audits.source_driver",audits(S),audits(D));eq("audits.type",audits(S),T.ordered_axiom_audits);
 eq("audits.qualified",audits(S),publicDecls.map(d=>A.module+"."+d.name));
 const ownerMap=new Map(C.whole_sources.map(w=>[w.module,w])),stdMap=new Map(K.whole_sources.map(w=>[w.module,w]));
 for(const [label,rows,owners] of [["project",C.contracts,ownerMap],["SDK",K.contracts,stdMap]]){
 for(const c of rows){const w=owners.get(c.module),k=label+"."+c.qualified_name;
 ck(k+".owner_present",!!w);if(!w)continue;
 eq(k+".source",c.source,w.source);eq(k+".owner_identity",pin(w.full_source_utf8),w.source);
 eq(k+".slice",w.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);
 eq(k+".start_byte",H.utf8(w.full_source_utf8.slice(0,c.source_start_utf16)).length,c.source_start_byte);
 eq(k+".end_byte",H.utf8(w.full_source_utf8.slice(0,c.source_end_utf16)).length,c.source_end_byte);
 ck(k+".complete_header",c.full_declaration.startsWith(c.full_header));
 eq(k+".header_pin",pin(c.full_header),c.header_identity);eq(k+".declaration_pin",pin(c.full_declaration),c.declaration_identity);
 if(label==="SDK")ck(k+".official_4_19",w.official_url.includes("/v4.19.0/"));
 else ck(k+".public_import",c.private===false || c.visibility==="public");}}
 const table=JSON.parse(I.providers.full_utf8);eq("providers.identity",pin(I.providers.full_utf8),I.providers.pin);eq("providers.current",I.providers.pin,I.current_authority.providers);
 eq("providers.count",table.providers.length,203);eq("closure.qualified_count",G.counts.qualified_parents,41);eq("closure.pending_count",G.counts.pending_parents,0);
 eq("closure.all_count",G.nodes.length,42);eq("closure.root",G.root,A.module);
 const ns=new Map(G.nodes.map(n=>[n.module,n])),order=G.topological_order;
 eq("closure.topological_names",order,G.nodes.map(n=>n.module));
 for(const n of G.nodes){const k="closure."+n.module;
 eq(k+".source_identity",pin(n.full_source_utf8),n.source);eq(k+".imports",imports(n.full_source_utf8),n.imports);
 for(const imp of n.imports){if(ns.has(imp))ck(k+".precedes."+imp,order.indexOf(imp)<order.indexOf(n.module));else ck(k+".standard."+imp,["Std","Lean.Elab.Tactic.Omega"].includes(imp));}
 if(n.module===A.module){eq(k+".own_source",n.source,A.source);eq(k+".own_status",n.status,"SOURCE_ONLY_UNCOMPILED");continue;}
 const q=n.qualification,p=table.providers[q.provider_index],binding=Q.bindings.find(x=>x.module===n.module);
 eq(k+".qualified_status",q.status,"QUALIFIED_ACTUAL203");eq(k+".row",binding.record,p);
 eq(k+".source",n.source,p.source);eq(k+".object",n.object,p.object);eq(k+".module",n.module,p.module);
 eq(k+".qualified_path",q.path,"providers["+q.provider_index+"]");eq(k+".authority",q.authority,I.current_authority.providers);}
 eq("qualification.count",Q.bindings.length,41);
 for(const c of C.contracts){const q=c.current_qualification,p=table.providers[q.provider_index],k="used_owner."+c.name;
 eq(k+".module",c.module,p.module);eq(k+".source",c.source,p.source);eq(k+".object",q.object,p.object);}
 eq("reuse.count",R.donors.length,10);
 for(const d of R.donors){const w=R.whole_owners.find(x=>x.module===d.module),local=decls.find(x=>x.name===d.name),q=d.donor_qualification,p=table.providers[q.provider_index],k="donor."+d.name;
 eq(k+".source",d.source,p.source);eq(k+".owner_identity",pin(w.full_source_utf8),d.source);ck(k+".whole_literal",w.full_source_utf8.includes(d.full_declaration));
 eq(k+".new_literal",local.full_declaration,d.full_declaration);eq(k+".recorded_new",d.new_declaration,local.full_declaration);eq(k+".subject_source",d.new_source,A.source);}
 for(let j=0;j<I.docs.ADDITION.files.length;j++){const a=I.docs.ADDITION.files[j];eq("addition."+j+".before",pin(a.full_before_utf8),a.before);eq("addition."+j+".after",pin(a.full_after_utf8),a.after);}
 ck("scope.growth_exception_explicit",publicDecls[3].full_header.includes("(hGrowth :")&&publicDecls[3].full_header.includes("(hRoom :"));
 ck("scope.return_literal",publicDecls[3].full_header.includes("(hreturn : f p = f 0)"));
 ck("scope.full_cap_fields",["right","center","finish","added","leftAdded","rightAdded"].every(x=>publicDecls[2].full_header.includes(x)));
 return {schema:"P196_SCALAR_PREFIX_STRIP_COMPLETE_STATIC_CHECKS_V1",subject:A,comparisons:checks.length,checks,findings:checks.filter(c=>!c.ok),source_compiler_invocations:0,imported_driver_invocations:0,native_invocations:0,finite_searches:0,original_endpoint_requests:0,ref_mutations:0};
}