function checkScalarCoreMiddlePacket40Repair(I,H){
 const checks=[],cache=new Map(),pin=s=>{if(!cache.has(s))cache.set(s,H.textPin(s));return cache.get(s);};
 const ck=(name,b)=>checks.push({name,ok:b===true}),eq=(name,a,b)=>ck(name,H.equal(a,b));
 const S=I.source.full_utf8,D=I.driver.full_utf8,A=I.subject,N=I.docs;
 const own=H.contractDeclarations(S),imports=s=>[...H.maskLean(s).matchAll(/^\s*import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]),audits=s=>[...s.matchAll(/^#print axioms ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]);
 eq("source.identity",pin(S),A.source);eq("driver.identity",pin(D),A.driver);
 eq("source.imports",imports(S),["P196.OriginalMotifScalarCoreProjection"]);eq("driver.imports",imports(D),[A.module]);
 ck("source.proof_gate",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(H.maskLean(S+D)));
 eq("declaration.count",own.length,19);eq("declaration.private_count",own.filter(x=>x.private).length,16);eq("declaration.public_count",own.filter(x=>!x.private).length,3);
 for(const [k,doc]of Object.entries(N))eq("document."+k+".pin",pin(JSON.stringify(doc,null,2)+"\n"),I.document_pins[k]);
 for(let i=0;i<own.length;i++){
  const d=own[i],r=N.DECLARATIONS.declarations[i],p="declaration."+d.name;
  eq(p+".source",r.source,A.source);eq(p+".header",r.full_header,d.full_header);eq(p+".body",r.full_declaration,d.full_declaration);eq(p+".private",r.private,d.private);
  eq(p+".utf16_start",r.source_start_utf16,d.source_start_utf16);eq(p+".utf16_end",r.source_end_utf16,d.source_end_utf16);
  eq(p+".byte_start",r.source_start_byte,H.utf8(S.slice(0,d.source_start_utf16)).length);eq(p+".byte_end",r.source_end_byte,H.utf8(S.slice(0,d.source_end_utf16)).length);
  eq(p+".header_identity",r.header_identity,pin(d.full_header));eq(p+".body_identity",r.declaration_identity,pin(d.full_declaration));
 }
 const names=own.filter(d=>!d.private).map(d=>A.namespace+"."+d.name);
 eq("types.names",N.TYPES.types.map(x=>x.qualified_name),names);eq("types.source_audits",audits(S),names);eq("types.driver_audits",audits(D),names);eq("types.packet_audits",N.TYPES.ordered_axiom_audits,names);eq("types.full_driver",N.TYPES.full_driver_utf8,D);
 for(const t of N.TYPES.types){
  const d=own.find(x=>x.name===t.name),p="type."+t.name;
  eq(p+".source",t.source,A.source);eq(p+".full_source_header",t.complete_source_type,d.full_header);
  eq(p+".full_imported_type",t.complete_imported_type,H.typeFromHeader(d.full_header));
  eq(p+".full_example",t.complete_imported_example,"example : "+t.complete_imported_type+" :=\n  @"+t.qualified_name);
  eq(p+".driver_extent",D.slice(t.driver_start_utf16,t.driver_end_utf16),t.complete_imported_example);
  eq(p+".source_extent",S.slice(t.source_start_utf16,t.source_end_utf16),d.full_header);
  eq(p+".source_byte_start",t.source_start_byte,H.utf8(S.slice(0,t.source_start_utf16)).length);eq(p+".source_byte_end",t.source_end_byte,H.utf8(S.slice(0,t.source_end_utf16)).length);
  eq(p+".type_identity",pin(t.complete_imported_type),t.type_identity);eq(p+".example_identity",pin(t.complete_imported_example),t.example_identity);
 }
 for(const [role,w]of Object.entries(I.authority_records))eq("authority."+role+".whole",pin(w.full_utf8),I.authority[role]);
 const providers=JSON.parse(I.authority_records.providers.full_utf8).providers;
 eq("authority.providers_count",providers.length,208);
 const G=N.CLOSURE,Q=N.QUALIFICATION,nodeMap=new Map(G.nodes.map(x=>[x.module,x]));
 eq("closure.authority",G.current_authority,I.authority);eq("qualification.authority",Q.current_authority,I.authority);
 eq("closure.root",G.root,A.module);eq("closure.counts",G.counts,{qualified_parents:40,pending_parents:1,own:1,total:42});
 eq("closure.node_count",G.nodes.length,42);eq("closure.topological_count",G.topological_order.length,42);
 const edges=[],standard=[];
 for(const n of G.nodes){
  const p="closure."+n.module;eq(p+".source_identity",pin(n.full_source_utf8),n.source);eq(p+".imports",imports(n.full_source_utf8),n.imports);
  eq(p+".topological_index",G.topological_order[n.index],n.module);
  for(const m of n.imports){if(m.startsWith("P196.")){edges.push({from:n.module,to:m});ck(p+".project_import."+m,nodeMap.has(m));ck(p+".earlier_import."+m,nodeMap.get(m).index<n.index);}else standard.push({from:n.module,to:m});}
  if(n.module===A.module){eq(p+".own_source",n.source,A.source);eq(p+".own_object",n.object,null);eq(p+".own_status",n.status,"SOURCE_ONLY_UNCOMPILED");}
  else if(n.module===I.parent.API.subject.module){
   eq(p+".pending_source",n.source,I.parent.API.subject.source);eq(p+".pending_status",n.status,"CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE");eq(p+".pending_object",n.object,null);
   eq(p+".pending_API",n.qualification.API,I.parent.API_pin);eq(p+".pending_peer",n.qualification.peer,I.parent.peer_pin);eq(p+".pending_closure",n.qualification.closure,I.parent.API.dependency_closure);
  }else{
   const matches=providers.filter(r=>r.module===n.module);eq(p+".provider_unique",matches.length,1);
   const r=matches[0],idx=providers.findIndex(r=>r.module===n.module);eq(p+".provider_source",n.source,r.source);eq(p+".provider_object",n.object,r.object);
   eq(p+".provider_index",n.qualification.provider_index,idx);eq(p+".provider_authority",n.qualification.authority,I.authority.providers);
  }
 }
 eq("closure.complete_edges",G.edges,edges);eq("closure.standard_edges",G.standard_edges,standard);
 eq("qualification.qualified_count",Q.qualified_imports.length,40);eq("qualification.pending_count",Q.pending_imports.length,1);
 for(const q of Q.qualified_imports){const n=nodeMap.get(q.module),r=providers.find(r=>r.module===q.module);eq("qualification."+q.module+".source",q.source,n.source);eq("qualification."+q.module+".object",q.object,n.object);eq("qualification."+q.module+".qualification",q.qualification,n.qualification);eq("qualification."+q.module+".complete_provider",q.complete_provider_record,r);}
 eq("qualification.pending_source",Q.pending_imports[0].source,I.parent.API.subject.source);eq("qualification.own_source",Q.own.source,A.source);eq("qualification.own_object",Q.own.object,null);
 eq("parent.API.whole",pin(I.parent.API_utf8),I.parent.API_pin);eq("parent.peer.whole",pin(I.parent.peer_utf8),I.parent.peer_pin);
 eq("parent.peer.status",I.parent.peer.status,"CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE");eq("parent.peer.findings",I.parent.peer.findings,[]);
 eq("parent.peer.source",I.parent.peer.subject.source,I.parent.API.subject.source);eq("parent.peer.API",I.parent.peer.subject.API,I.parent.API_pin);
 const C=N.CONTRACTS;eq("contracts.count",C.contracts.length,26);eq("contracts.owners",C.whole_sources.length,7);
 for(const w of C.whole_sources){eq("contract_owner."+w.module+".whole",pin(w.full_source_utf8),w.source);eq("contract_owner."+w.module+".closure",w.source,nodeMap.get(w.module).source);}
 for(const c of C.contracts){
  const w=C.whole_sources.find(w=>w.module===c.module),p="contract."+c.qualified_name;
  eq(p+".source",c.source,w.source);eq(p+".extent",w.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);ck(p+".header_prefix",c.full_declaration.startsWith(c.full_header));
  eq(p+".header_identity",pin(c.full_header),c.header_identity);eq(p+".body_identity",pin(c.full_declaration),c.declaration_identity);eq(p+".byte_start",H.utf8(w.full_source_utf8.slice(0,c.source_start_utf16)).length,c.source_start_byte);eq(p+".byte_end",H.utf8(w.full_source_utf8.slice(0,c.source_end_utf16)).length,c.source_end_byte);
  eq(p+".qualification",c.qualification,nodeMap.get(c.module).qualification);
 }
 const K=N.SDK;eq("SDK.release",K.release,"Lean v4.19.0");eq("SDK.contract_count",K.contracts.length,59);eq("SDK.owner_count",K.whole_sources.length,12);
 for(const w of K.whole_sources){eq("SDK_owner."+w.module+".whole",pin(w.full_source_utf8),w.source);ck("SDK_owner."+w.module+".official",/^https:\/\/(?:raw\.githubusercontent\.com|github\.com)\/leanprover\/lean4\/(?:blob\/)?v4\.19\.0\//.test(w.official_url));}
 for(const c of K.contracts){
  const w=K.whole_sources.find(w=>w.module===c.module),p="SDK."+c.qualified_name;
  eq(p+".source",c.source,w.source);eq(p+".extent",w.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);ck(p+".header",c.full_declaration.startsWith(c.full_header));eq(p+".header_identity",pin(c.full_header),c.header_identity);eq(p+".body_identity",pin(c.full_declaration),c.declaration_identity);eq(p+".byte_start",H.utf8(w.full_source_utf8.slice(0,c.source_start_utf16)).length,c.source_start_byte);eq(p+".byte_end",H.utf8(w.full_source_utf8.slice(0,c.source_end_utf16)).length,c.source_end_byte);eq(p+".official",c.official_url.replace("https://github.com/leanprover/lean4/blob/","https://raw.githubusercontent.com/leanprover/lean4/"),w.official_url.replace("https://github.com/leanprover/lean4/blob/","https://raw.githubusercontent.com/leanprover/lean4/"));
 }
 for(const b of K.generated_declaration_bindings){const c=K.contracts[b.contract_index];eq("SDK.generated."+b.name+".owner",c.qualified_name,b.owner);eq("SDK.generated."+b.name+".source",c.source,b.source);eq("SDK.generated."+b.name+".header",c.full_header,b.owner_header);}
 for(const w of K.default_import_route.whole_route_sources)eq("SDK.route."+w.module+".whole",pin(w.full_source_utf8),w.source);
 eq("SDK.Omega.boundary",K.inherited_Omega_SDK,I.inherited_Omega_SDK);
 const R=N.REUSE;eq("reuse.literal_count",R.literal_private_adapters.length,2);eq("reuse.new_helpers",R.new_private_helpers.length,14);eq("reuse.direct_count",R.direct_public_uses.length,7);
 for(const r of R.literal_private_adapters){const d=own.find(d=>d.name===r.name),c=C.contracts.find(c=>c.name===r.name&&c.source.git_blob===r.donor_source.git_blob);eq("reuse."+r.name+".source",r.donor_source,c.source);eq("reuse."+r.name+".header",d.full_header,c.full_header);eq("reuse."+r.name+".body",d.full_declaration,c.full_declaration);eq("reuse."+r.name+".record",r.full_declaration,c.full_declaration);}
 eq("addition.source",N.ADDITION.files[0].after_utf8,S);eq("addition.driver",N.ADDITION.files[1].after_utf8,D);eq("addition.before",N.ADDITION.files.map(x=>x.before_utf8),[I.repair.previous_source.full_utf8,D]);
 const W=JSON.parse(I.working_packet.full_utf8);eq("working_packet.whole",pin(I.working_packet.full_utf8),I.working_packet.pin);eq("working_packet.source",W.lean_source,S);eq("working_packet.driver",W.full_type_driver,D);eq("working_packet.headers",W.public_headers,own.filter(x=>!x.private).map(d=>d.full_header));
 const E=I.definition_correspondence,body=d=>d.full_declaration.slice(d.full_declaration.indexOf(":=")+2).trim(),norm=s=>s.replace(/\s+/g,"");
 eq("definition.correspondence.whole",pin(JSON.stringify(E,null,2)+"\n"),I.definition_correspondence_pin);
 for(const w of I.definition_sources)eq("definition.external."+w.module+".whole",pin(w.full_source_utf8),w.source);
 const c=H.contractDeclarations(I.definition_sources[0].full_source_utf8).find(d=>d.name==="centerCoefficient"),l=H.contractDeclarations(I.definition_sources[1].full_source_utf8).find(d=>d.name==="leadingCoefficient"),ours=own.find(d=>d.name==="middlePacket");
 const expanded=body(c).replace(/\bV\b/g,"W").replace("leadingCoefficient m S W n","("+body(l).replace(/\bV\b/g,"W")+")");
 eq("definition.external_center_literal",E.external_center.full_declaration,c.full_declaration);eq("definition.external_leading_literal",E.external_leading.full_declaration,l.full_declaration);eq("definition.own_literal",E.our_definition.full_declaration,ours.full_declaration);eq("definition.expanded",E.expanded_external_body,expanded);eq("definition.same_J_expression",norm(body(ours)),norm(expanded));eq("definition.substitution",E.substitution,{external_m:"m",external_S:"S",external_K:"K",external_V:"W",external_n:"n"});
 eq("scope.exact_two_source_regions",N.ADDITION.source_amendments,2);eq("scope.no_driver_change",N.ADDITION.driver_amendments,0);
 for(const [k,v]of Object.entries(N.WORK.execution))eq("scope."+k,v,0);

 const Z=I.repair,J=JSON.parse(Z.inverse.full_utf8),old=H.contractDeclarations(Z.previous_source.full_utf8);
 eq("repair.previous_source_identity",pin(Z.previous_source.full_utf8),Z.previous_source.pin);
 eq("repair.previous_driver_identity",pin(Z.previous_driver.full_utf8),Z.previous_driver.pin);
 eq("repair.driver_literal",D,Z.previous_driver.full_utf8);eq("repair.driver_pin_literal",A.driver,Z.previous_driver.pin);
 eq("repair.inverse_identity",pin(Z.inverse.full_utf8),Z.inverse.pin);eq("repair.inverse.before",J.before,Z.previous_source.pin);eq("repair.inverse.after",J.after,A.source);
 eq("repair.inverse.full_before",J.full_before_utf8,Z.previous_source.full_utf8);eq("repair.inverse.full_after",J.full_after_utf8,S);
 eq("repair.inverse.driver_before",J.driver_before,A.driver);eq("repair.inverse.driver_after",J.driver_after,A.driver);eq("repair.inverse.driver_full",J.full_driver_utf8,D);
 eq("repair.two_regions",J.regions.length,2);eq("repair.changed_names",J.regions.map(r=>r.name),Z.changed_private_names);
 let backward=S,forward=Z.previous_source.full_utf8;
 for(const r of [...J.regions].sort((a,b)=>b.new_start_utf16-a.new_start_utf16)){eq("repair.region."+r.name+".new_slice",S.slice(r.new_start_utf16,r.new_end_utf16),r.after);eq("repair.region."+r.name+".after_digest",pin(r.after),r.after_identity);backward=backward.slice(0,r.new_start_utf16)+r.before+backward.slice(r.new_end_utf16);}
 for(const r of [...J.regions].sort((a,b)=>b.old_start_utf16-a.old_start_utf16)){eq("repair.region."+r.name+".old_slice",Z.previous_source.full_utf8.slice(r.old_start_utf16,r.old_end_utf16),r.before);eq("repair.region."+r.name+".before_digest",pin(r.before),r.before_identity);forward=forward.slice(0,r.old_start_utf16)+r.after+forward.slice(r.old_end_utf16);}
 eq("repair.backward_whole",backward,Z.previous_source.full_utf8);eq("repair.forward_whole",forward,S);
 eq("repair.all_headers_literal",old.map(d=>d.full_header),own.map(d=>d.full_header));
 for(const d of old){const n=own.find(x=>x.name===d.name);if(!Z.changed_private_names.includes(d.name))eq("repair.unchanged_body."+d.name,d.full_declaration,n.full_declaration);else ck("repair.private_changed."+d.name,d.private&&n.private&&d.full_declaration!==n.full_declaration);}
 const g0=old.find(d=>d.name==="getD_append_shift"),g1=own.find(d=>d.name===g0.name),w0=old.find(d=>d.name==="column_of_band_shape"),w1=own.find(d=>d.name===w0.name);
 eq("repair.getD_exact_patch",g1.full_declaration,g0.full_declaration.replace("  | nil => rfl","  | nil => simp only [List.nil_append, List.length_nil, Nat.zero_add]"));
 eq("repair.width_exact_patch",w1.full_declaration,w0.full_declaration.replace("List.length_nil, Nat.one_mul, List.length_reverse]","List.length_nil, Nat.zero_add, Nat.one_mul, List.length_reverse]"));
 for(let i=0;i<N.TYPES.types.length;i++){const n=N.TYPES.types[i],o=Z.previous_types[i];eq("repair.type."+i+".statement",n.complete_source_type,o.complete_source_type);eq("repair.type."+i+".full_imported",n.complete_imported_type,o.complete_imported_type);eq("repair.type."+i+".driver_example",n.complete_imported_example,o.complete_imported_example);}
 eq("repair.SDK_contracts_literal",N.SDK.contracts,Z.previous_SDK_contracts);
 eq("repair.SDK_owners_literal",N.SDK.whole_sources.map(w=>({module:w.module,source:w.source,official_url:w.official_url})),Z.previous_SDK_owners);
 eq("repair.SDK_generated_literal",N.SDK.generated_declaration_bindings,Z.previous_SDK_generated_bindings);
 for(const name of ["Nat.zero_add","Nat.one_mul"])ck("repair.existing_SDK."+name,N.SDK.contracts.some(c=>c.qualified_name===name));
 eq("repair.diagnostic_identity",pin(Z.diagnostic.full_utf8),Z.diagnostic.pin);eq("repair.diagnostic_inverse",J.diagnostic,Z.diagnostic.pin);eq("repair.full_diagnostic_inverse",J.full_diagnostic_utf8,Z.diagnostic.full_utf8);
 ck("repair.measured_nil_site",Z.diagnostic.full_utf8.includes(":72:11: error:")&&Z.diagnostic.full_utf8.includes("([] ++ B).getD ([].length + i) 0"));
 ck("repair.measured_width_site",Z.diagnostic.full_utf8.includes(":94:49: error:")&&Z.diagnostic.full_utf8.includes("(0 + 1) * N"));
 eq("repair.previous_API_identity",pin(Z.previous_API.full_utf8),Z.previous_API.pin);eq("repair.previous_peer_identity",pin(Z.previous_Root_peer.full_utf8),Z.previous_Root_peer.pin);
 const pa=JSON.parse(Z.previous_API.full_utf8),pp=JSON.parse(Z.previous_Root_peer.full_utf8);
 eq("repair.previous_API_source",pa.subject.source,Z.previous_source.pin);eq("repair.previous_peer_source",pp.subject.source,Z.previous_source.pin);eq("repair.previous_peer_API",pp.subject.API,Z.previous_API.pin);
 const current=JSON.parse(I.authority_records.current.full_utf8);
 ck("repair.new_identity",A.source.git_blob!==Z.previous_source.pin.git_blob);ck("repair.fresh_against208",!current.excluded_source_ids.includes(A.source.git_blob));
 eq("repair.current_pending",Z.source_native_status,"FRESH_SOURCE_NOT_INVOKED");eq("repair.original_rejected",Z.previous_native_status,"NATIVE40_SOURCE_REJECTED");

 return{schema:"P196_SCALAR_CORE_MIDDLE_PACKET_NATIVE40_REPAIR_CHECKS_V1",subject:A,comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),native_invocations:0,source_compiler_invocations:0,imported_driver_invocations:0,grid_evaluations:0,original_endpoint_requests:0,ref_mutations:0};
}
