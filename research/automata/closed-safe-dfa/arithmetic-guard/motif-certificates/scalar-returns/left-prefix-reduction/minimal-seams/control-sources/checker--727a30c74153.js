function checkScalarPrefixMinimal(I,H){
 const checks=[],pc=new Map();const pin=s=>{if(!pc.has(s))pc.set(s,H.textPin(s));return pc.get(s);};
 const ck=(name,ok)=>checks.push({name,ok:ok===true}),eq=(name,a,b)=>ck(name,H.equal(a,b));
 const S=I.source.full_utf8,D=I.driver.full_utf8,A=I.subject,N=I.docs,C=N.CONTRACTS,K=N.SDK,G=N.CLOSURE,Q=N.QUALIFICATION,R=N.REUSE,T=N.TYPES;
 const imports=s=>[...H.maskLean(s).matchAll(/^\s*import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);
 const audits=s=>[...s.matchAll(/^#print axioms ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]);
 eq("source.identity",pin(S),A.source);eq("driver.identity",pin(D),A.driver);
 eq("source.imports",imports(S),["P196.OriginalMotifScalarPrefixStrip","P196.OriginalMotifScalarLeftStockPositive","P196.OriginalMotifSixTwelveAliasSeam"]);
 eq("driver.imports",imports(D),[A.module]);ck("source.proof_gate",!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|constant)\b/m.test(S+D));
 for(const [n,o]of Object.entries(N))eq("document."+n+".identity",pin(JSON.stringify(o,null,2)+"\n"),I.document_pins[n]);
 const own=H.contractDeclarations(S),ds=N.DECLARATIONS.declarations;
 eq("declarations.count",own.length,12);eq("declarations.private",own.filter(x=>x.private).length,9);eq("declarations.full_source",N.DECLARATIONS.full_source_utf8,S);
 for(let j=0;j<ds.length;j++){const a=ds[j],b=own[j],k="declaration."+j;
 eq(k+".name",a.name,b.name);eq(k+".source",a.source,A.source);eq(k+".header",a.full_header,b.full_header);eq(k+".body",a.full_declaration,b.full_declaration);
 eq(k+".slice",S.slice(a.source_start_utf16,a.source_end_utf16),a.full_declaration);eq(k+".start_byte",H.utf8(S.slice(0,a.source_start_utf16)).length,a.source_start_byte);eq(k+".end_byte",H.utf8(S.slice(0,a.source_end_utf16)).length,a.source_end_byte);
 eq(k+".header_pin",pin(a.full_header),a.header_identity);eq(k+".body_pin",pin(a.full_declaration),a.declaration_identity);}
 const pub=ds.filter(d=>!d.private);eq("types.count",T.types.length,3);eq("types.full_driver",T.full_driver_utf8,D);
 for(let j=0;j<T.types.length;j++){const t=T.types[j],d=pub[j],k="type."+j;
 eq(k+".source",t.source,A.source);eq(k+".name",t.name,d.name);eq(k+".header",t.complete_source_type,d.full_header);
 eq(k+".source_slice",S.slice(t.source_start_utf16,t.source_end_utf16),t.complete_source_type);
 eq(k+".start_byte",H.utf8(S.slice(0,t.source_start_utf16)).length,t.source_start_byte);eq(k+".end_byte",H.utf8(S.slice(0,t.source_end_utf16)).length,t.source_end_byte);
 eq(k+".complete_type",t.complete_imported_type,H.typeFromHeader(d.full_header));
 eq(k+".example",t.complete_imported_example,("example : "+t.complete_imported_type+" :=\n  @"+t.qualified_name).trimEnd());
 eq(k+".driver_slice",D.slice(t.driver_start_utf16,t.driver_end_utf16),t.complete_imported_example);
 eq(k+".type_pin",pin(t.complete_imported_type),t.type_identity);eq(k+".example_pin",pin(t.complete_imported_example),t.example_identity);
 eq(k+".audit_command",t.axiom_audit,"#print axioms "+t.qualified_name);}
 eq("audits.source_driver",audits(S),audits(D));eq("audits.types",audits(S),T.ordered_axiom_audits);eq("audits.public",audits(S),pub.map(d=>A.module+"."+d.name));
 eq("project.count",C.contracts.length,13);eq("project.owners",C.whole_sources.length,8);eq("SDK.count",K.contracts.length,41);eq("SDK.owners",K.whole_sources.length,9);
 for(const [label,rows,wholes]of [["project",C.contracts,C.whole_sources],["SDK",K.contracts,K.whole_sources]]){
 const owners=new Map(wholes.map(w=>[w.module,w]));
 for(const c of rows){const w=owners.get(c.module),k=label+"."+c.qualified_name;ck(k+".owner",!!w);if(!w)continue;
 eq(k+".source",c.source,w.source);eq(k+".owner_pin",pin(w.full_source_utf8),w.source);
 eq(k+".slice",w.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);
 eq(k+".start_byte",H.utf8(w.full_source_utf8.slice(0,c.source_start_utf16)).length,c.source_start_byte);eq(k+".end_byte",H.utf8(w.full_source_utf8.slice(0,c.source_end_utf16)).length,c.source_end_byte);
 ck(k+".header_prefix",c.full_declaration.startsWith(c.full_header));eq(k+".header_pin",pin(c.full_header),c.header_identity);eq(k+".body_pin",pin(c.full_declaration),c.declaration_identity);
 if(label==="SDK")ck(k+".official_4_19",w.official_url.includes("/v4.19.0/"));else ck(k+".public_import",c.private===false||c.visibility==="public");}}
 eq("SDK.generated_count",K.generated_declaration_bindings.length,14);
 for(const b of K.generated_declaration_bindings){const c=K.contracts[b.contract_index],k="SDK.generated."+b.name;ck(k+".row",!!c);if(!c)continue;eq(k+".owner",b.owner,c.qualified_name);eq(k+".source",b.source,c.source);eq(k+".header",b.owner_header,c.full_header);}
 const table=JSON.parse(I.providers.full_utf8);eq("providers.pin",pin(I.providers.full_utf8),I.providers.pin);eq("providers.authority",I.providers.pin,I.current_authority.providers);eq("providers.count",table.providers.length,203);
 eq("closure.qualified_count",G.counts.qualified_parents,44);eq("closure.pending_count",G.counts.pending_parents,2);eq("closure.total",G.nodes.length,47);eq("closure.root",G.root,A.module);
 const ns=new Map(G.nodes.map(n=>[n.module,n])),order=G.topological_order,pending=new Map(Q.pending.map(q=>[q.module,q]));
 eq("closure.unique_nodes",ns.size,47);eq("closure.order",order,G.nodes.map(n=>n.module));eq("qualification.count",Q.bindings.length,44);eq("qualification.pending",Q.pending.length,2);
 for(const n of G.nodes){const k="closure."+n.module;
 eq(k+".source_pin",pin(n.full_source_utf8),n.source);eq(k+".imports",imports(n.full_source_utf8),n.imports);
 for(const imp of n.imports){if(ns.has(imp))ck(k+".precedes."+imp,order.indexOf(imp)<order.indexOf(n.module));else ck(k+".standard."+imp,["Std","Lean.Elab.Tactic.Omega"].includes(imp));}
 if(n.module===A.module){eq(k+".own_source",n.source,A.source);eq(k+".own_status",n.status,"SOURCE_ONLY_UNCOMPILED");eq(k+".own_object",n.object,null);continue;}
 if(pending.has(n.module)){const q=pending.get(n.module);eq(k+".pending_source",n.source,q.source);eq(k+".pending_status",n.status,"CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE");eq(k+".pending_object",n.object,null);for(const key of ["source","driver","API","peer","closure"])eq(k+".pending."+key,n.qualification[key],q[key]);continue;}
 const q=n.qualification,p=table.providers[q.provider_index],binding=Q.bindings.find(x=>x.module===n.module);
 ck(k+".provider",!!p);if(!p)continue;eq(k+".qualified_status",q.status,"QUALIFIED_ACTUAL203");eq(k+".row",binding.record,p);eq(k+".source",n.source,p.source);eq(k+".object",n.object,p.object);eq(k+".module",n.module,p.module);
 eq(k+".path",q.path,"providers["+q.provider_index+"]");eq(k+".authority",q.authority,I.current_authority.providers);}
 const seen=new Set(),walk=m=>{if(seen.has(m))return;seen.add(m);for(const q of ns.get(m).imports)if(ns.has(q))walk(q);};walk(A.module);eq("closure.all_reachable",seen.size,47);
 for(const c of C.contracts){const q=c.current_qualification,k="used_owner."+c.name;if(pending.has(c.module)){const p=pending.get(c.module);eq(k+".pending_source",c.source,p.source);for(const key of ["source","driver","API","peer","closure"])eq(k+".pending."+key,q[key],p[key]);}else{const p=table.providers[q.provider_index];eq(k+".module",c.module,p.module);eq(k+".source",c.source,p.source);eq(k+".object",q.object,p.object);}}
 for(const W of I.pending_parents){const p=pending.get(W.module),api=W.API.object,peer=W.peer.object,k="pending."+W.module;
 eq(k+".API_pin",pin(JSON.stringify(api,null,2)+"\n"),p.API);eq(k+".peer_pin",pin(JSON.stringify(peer,null,2)+"\n"),p.peer);
 eq(k+".API_source",api.subject.source,p.source);eq(k+".API_driver",api.subject.driver,p.driver);eq(k+".closure",api.dependency_closure,p.closure);
 eq(k+".source_full",pin(api.subject.full_source_utf8),p.source);eq(k+".graph_source",api.subject.full_source_utf8,ns.get(W.module).full_source_utf8);
 eq(k+".peer_status",peer.status,"CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE");eq(k+".peer_source",peer.subject.source,p.source);eq(k+".peer_driver",peer.subject.driver,p.driver);eq(k+".peer_API",peer.subject.API,p.API);eq(k+".peer_findings",peer.findings,[]);
 for(const c of C.contracts.filter(x=>x.module===W.module)){const d=api.own_declarations.find(x=>x.name===c.name);eq(k+".contract_header."+c.name,c.full_header,d.full_header);eq(k+".contract_body."+c.name,c.full_declaration,d.full_declaration);}}
 eq("reuse.count",R.donors.length,3);
 for(const d of R.donors){const w=R.whole_owners.find(x=>x.module===d.module),local=ds.find(x=>x.name===d.name),q=d.donor_qualification,p=table.providers[q.provider_index],k="donor."+d.name;
 eq(k+".source",d.source,p.source);eq(k+".owner_pin",pin(w.full_source_utf8),d.source);ck(k+".owner_literal",w.full_source_utf8.includes(d.full_declaration));eq(k+".new_literal",local.full_declaration,d.full_declaration);eq(k+".recorded_new",d.new_declaration,local.full_declaration);eq(k+".subject_source",d.new_source,A.source);}
 for(let j=0;j<N.ADDITION.files.length;j++){const a=N.ADDITION.files[j];eq("addition."+j+".before",pin(a.full_before_utf8),a.before);eq("addition."+j+".after",pin(a.full_after_utf8),a.after);}
 const inv=I.source_inverse;eq("inverse.pin",pin(JSON.stringify(inv,null,2)+"\n"),I.source_inverse_pin);eq("inverse.before_pin",pin(inv.full_before_utf8),inv.before);eq("inverse.after_pin",pin(inv.full_after_utf8),inv.after);eq("inverse.current",inv.full_after_utf8,S);eq("inverse.region_count",inv.regions.length,1);
 let forward=inv.full_before_utf8,back=S;for(const r of inv.regions){eq("inverse.before_slice",forward.slice(r.offset_utf16,r.offset_utf16+r.before.length),r.before);forward=forward.slice(0,r.offset_utf16)+r.after+forward.slice(r.offset_utf16+r.before.length);}for(const r of inv.regions.slice().reverse()){eq("inverse.after_slice",back.slice(r.offset_utf16,r.offset_utf16+r.after.length),r.after);back=back.slice(0,r.offset_utf16)+r.before+back.slice(r.offset_utf16+r.after.length);}
 eq("inverse.forward",forward,S);eq("inverse.backward",back,inv.full_before_utf8);
 const old=H.contractDeclarations(inv.full_before_utf8);for(let j=0;j<own.length;j++){eq("inverse.header_literal."+j,own[j].full_header,old[j].full_header);if(own[j].name!=="bad_growth_witness")eq("inverse.unchanged_body."+j,own[j].full_declaration,old[j].full_declaration);}
 ck("scope.no_added_room_premises",!/\(h(?:Last|Room|Growth)\s*:/.test(pub[2].full_header));
 ck("scope.full_return",pub[2].full_header.includes("(hreturn : f p = f 0)")&&pub[2].full_header.includes("g p = g 0"));
 ck("scope.same_period",pub[2].full_header.includes("(v : ∀ j, j < p → MotifEdge (g j) (g (j+1)))"));
 ck("scope.full_caps",["(g j).motif = (f j).motif","(g j).right = (f j).right","(g j).center = (f j).center"].every(x=>pub[2].full_header.includes(x)));
 ck("scope.all_nine_edge_fields",["overflow","port","finish","outMotif","outRight","bridge","added","leftAdded","rightAdded"].every(x=>pub[2].full_header.includes("(v j hj)."+x+" = (e j hj)."+x)));
 ck("scope.seam_15_3",pub[2].full_header.includes("(A ++ [15]) ++ [6]")&&pub[2].full_header.includes("(A ++ [3]) ++ [12]"));
 ck("scope.original_states",pub[2].full_header.includes("⟨1,1,0,5,true⟩")&&pub[2].full_header.includes("⟨1,0,1,4,true⟩"));
 ck("scope.left_length_bound",pub[2].full_header.includes("(g 0).left.length ≤ (f 0).left.length"));
 return{schema:"P196_SCALAR_PREFIX_MINIMAL_COMPLETE_STATIC_CHECKS_V1",subject:A,comparisons:checks.length,checks,findings:checks.filter(c=>!c.ok),source_compiler_invocations:0,imported_driver_invocations:0,native_invocations:0,finite_searches:0,original_endpoint_requests:0,ref_mutations:0};
}
