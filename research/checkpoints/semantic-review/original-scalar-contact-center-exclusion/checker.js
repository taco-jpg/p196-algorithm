function checkContactCenterPacket(I,H){
 const checks=[],cache=new Map(),pin=s=>{if(!cache.has(s))cache.set(s,H.textPin(s));return cache.get(s);};
 const ck=(name,condition)=>checks.push({name,ok:condition===true}),eq=(name,a,b)=>ck(name,H.equal(a,b)),norm=s=>s.replace(/\s+/g," ").trim();
 const sub=I.subject,source=I.source.full_utf8,driver=I.driver.full_utf8;
 const D=I.docs.DECLARATIONS,T=I.docs.TYPES,C=I.docs.CONTRACTS,S=I.docs.SDK,G=I.docs.CLOSURE,Q=I.docs.QUALIFICATION,R=I.docs.REUSE,A=I.docs.ADDITION,W=I.docs.WORK;
 const own=H.contractDeclarations(source),audits=s=>[...s.matchAll(/^#print axioms ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]);
 eq("source.complete_identity",pin(source),sub.source);eq("driver.complete_identity",pin(driver),sub.driver);
 eq("source.input_pin",I.source.pin,sub.source);eq("driver.input_pin",I.driver.pin,sub.driver);
 eq("Root.packet.hash",pin(I.original_packet.full_utf8),I.original_packet.pin);
 const root=JSON.parse(I.original_packet.full_utf8);
 eq("Root.whole_source_literal",root.subject.full_source_utf8,source);eq("Root.whole_driver_literal",root.subject.full_driver_utf8,driver);
 eq("source.six_declarations",own.length,6);eq("source.four_private",own.filter(d=>d.private).length,4);eq("source.two_public",own.filter(d=>!d.private).length,2);
 ck("source.no_admission_or_alternate_evaluator",!(/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(H.maskLean(source+"\n"+driver))));
 ck("source.no_unbounded_resource_option",!(/\b(?:maxRecDepth|maxHeartbeats)\s+0\b/.test(H.maskLean(source+"\n"+driver))));
 eq("source.sole_import",[...H.maskLean(source).matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]),["P196.OriginalMotifScalarMinimumOneContact"]);
 eq("driver.sole_import",[...H.maskLean(driver).matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]),[sub.module]);
 eq("source.ordered_audits",audits(source),T.ordered_axiom_audits);eq("driver.ordered_audits",audits(driver),T.ordered_axiom_audits);
 eq("type.count",T.types.length,2);eq("audit.count",T.ordered_axiom_audits.length,2);
 for(const [k,doc]of Object.entries(I.docs)){
  eq("document."+k+".hash",pin(JSON.stringify(doc,null,2)+"\n"),I.document_pins[k]);
  if(doc.subject){eq("document."+k+".source",doc.subject.source,sub.source);eq("document."+k+".driver",doc.subject.driver,sub.driver);}
 }
 eq("declarations.whole_source",D.full_source_utf8,source);
 eq("declarations.complete_names",D.declarations.map(d=>d.name),own.map(d=>d.name));
 for(const d of D.declarations){
  const p=own.find(x=>x.name===d.name);
  eq("decl."+d.name+".source",d.source,sub.source);eq("decl."+d.name+".full_extent",source.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);
  eq("decl."+d.name+".header_extent",source.slice(d.source_start_utf16,d.source_start_utf16+d.full_header.length),d.full_header);
  eq("decl."+d.name+".header_hash",pin(d.full_header),d.header_identity);eq("decl."+d.name+".body_hash",pin(d.full_declaration),d.declaration_identity);
  eq("decl."+d.name+".byte_start",pin(source.slice(0,d.source_start_utf16)).bytes,d.source_start_byte);
  eq("decl."+d.name+".byte_end",pin(source.slice(0,d.source_end_utf16)).bytes,d.source_end_byte);
  eq("decl."+d.name+".private",d.private,p.private);
 }
 eq("types.whole_driver",T.full_driver_utf8,driver);
 for(const t of T.types){
  const d=D.declarations.find(x=>x.qualified_name===t.qualified_name);
  ck("type."+t.name+".public_declaration",!!d&&!d.private);
  if(!d)continue;
  eq("type."+t.name+".source_header",t.complete_source_type,d.full_header);
  eq("type."+t.name+".source_forall",norm(t.complete_imported_type),norm(H.typeFromHeader(d.full_header)));
  eq("type."+t.name+".example_extent",driver.slice(t.driver_start_utf16,t.driver_end_utf16),t.complete_imported_example);
  const m=/^example\s*:\s*([\s\S]*?)\s*:=\s*\n\s*@([A-Za-z0-9_.]+)$/.exec(t.complete_imported_example);
  ck("type."+t.name+".explicit_complete_example",!!m);
  if(m){eq("type."+t.name+".actual_example_type",norm(m[1]),norm(t.complete_imported_type));eq("type."+t.name+".explicit_callee",m[2],t.qualified_name);}
  eq("type."+t.name+".hash",pin(t.complete_imported_type),t.type_identity);eq("type."+t.name+".example_hash",pin(t.complete_imported_example),t.example_identity);
  eq("type."+t.name+".audit",t.axiom_audit,t.qualified_name);
 }
 for(const [k,w]of Object.entries(I.authority_records)){eq("authority."+k+".whole_hash",pin(w.full_utf8),w.pin);eq("authority."+k+".pin",w.pin,I.authority[k]);}
 const providers=JSON.parse(I.authority_records.providers.full_utf8),P=providers.providers,rat=JSON.parse(I.authority_records.ratification.full_utf8);
 eq("authority.provider_count",P.length,195);eq("authority.ratification_actual",{providers:I.authority.providers,current:I.authority.current,adoption:I.authority.adoption},rat.actual_authority);
 eq("authority.current_count",JSON.parse(I.authority_records.current.full_utf8).count,1130);
 eq("closure.current_authority",G.current_authority,I.authority);eq("qualification.current_authority",Q.current_authority,I.authority);
 const nm=new Map(G.nodes.map(n=>[n.module,n])),pos=new Map(G.topological_order.map((m,i)=>[m,i])),expectedEdges=[],expectedStd=[];
 eq("closure.unique_nodes",nm.size,G.nodes.length);eq("closure.node_count",G.nodes.length,47);
 eq("closure.node_order",G.nodes.map(n=>n.module),G.topological_order);
 for(const n of G.nodes){
  eq("node."+n.module+".whole_source_hash",pin(n.full_source_utf8),n.source);
  const imports=[...H.maskLean(n.full_source_utf8).matchAll(/^\s*import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);
  eq("node."+n.module+".imports",imports,n.imports);
  for(const m of imports){(m.startsWith("P196.")?expectedEdges:expectedStd).push({from:n.module,to:m});if(m.startsWith("P196.")){ck("edge."+n.module+"."+m+".present",nm.has(m));ck("edge."+n.module+"."+m+".ordered",pos.get(m)<pos.get(n.module));}else ck("SDK.edge."+m,["Std","Lean.Elab.Tactic.Omega"].includes(m));}
  const i=P.findIndex(r=>r.module===n.module);
  if(n.status==="QUALIFIED_ACTUAL195"){
   ck("node."+n.module+".qualified",i>=0);
   if(i>=0){eq("node."+n.module+".source",n.source,P[i].source);eq("node."+n.module+".object",n.object,P[i].object);eq("node."+n.module+".authority",n.qualification.authority,I.authority.providers);eq("node."+n.module+".provider_index",n.qualification.provider_index,i);eq("node."+n.module+".provider_path",n.qualification.path,"providers["+i+"]");}
  }else{
   ck("node."+n.module+".no_native_admission",i<0&&n.object===null);
   if(n.module===sub.module)eq("node.own.source",n.source,sub.source);
   else{
    const p=I.parents.find(p=>p.module===n.module);ck("pending."+n.module+".exact_parent",!!p);
    if(p){const api=JSON.parse(p.API.full_utf8),peer=JSON.parse(p.peer.full_utf8);eq("pending."+n.module+".source",n.source,api.subject.source);eq("pending."+n.module+".whole_source",n.full_source_utf8,api.subject.full_source_utf8);eq("pending."+n.module+".API",n.qualification.API,p.API.pin);eq("pending."+n.module+".peer",n.qualification.peer,p.peer.pin);eq("pending."+n.module+".peer_source",peer.subject.source,n.source);eq("pending."+n.module+".peer_driver",peer.subject.driver,api.subject.driver);eq("pending."+n.module+".peer_API",peer.subject.API,p.API.pin);eq("pending."+n.module+".peer_status",peer.status,"CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE");}
   }
  }
 }
 eq("closure.actual_project_edges",G.edges,expectedEdges);eq("closure.actual_standard_edges",G.standard_edges,expectedStd);
 eq("closure.counts",G.counts,{qualified_parents:42,pending_parents:4,own:1,total:47});
 eq("qualification.qualified_count",Q.qualified_imports.length,42);eq("qualification.pending_count",Q.pending_imports.length,4);
 for(const r of Q.qualified_imports){const i=P.findIndex(p=>p.module===r.module);ck("qualification."+r.module+".found",i>=0);if(i>=0){eq("qualification."+r.module+".complete_scope",r.complete_provider_record,P[i]);eq("qualification."+r.module+".source",r.source,P[i].source);eq("qualification."+r.module+".object",r.object,P[i].object);eq("qualification."+r.module+".closure",r.qualification,nm.get(r.module).qualification);}}
 for(const p of I.parents){eq("parent."+p.module+".API_hash",pin(p.API.full_utf8),p.API.pin);eq("parent."+p.module+".peer_hash",pin(p.peer.full_utf8),p.peer.pin);}
 eq("project.contract_count",C.contracts.length,17);eq("project.whole_owner_count",C.whole_sources.length,10);
 const owners=new Map(C.whole_sources.map(s=>[s.module,s]));
 for(const s of C.whole_sources){eq("owner."+s.module+".whole_hash",pin(s.full_source_utf8),s.source);eq("owner."+s.module+".closure_source",s.source,nm.get(s.module).source);eq("owner."+s.module+".closure_text",s.full_source_utf8,nm.get(s.module).full_source_utf8);}
 function extents(label,r,s){
  eq(label+".source",r.source,s.source);eq(label+".full_extent",s.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);
  eq(label+".header_extent",s.full_source_utf8.slice(r.source_start_utf16,r.source_start_utf16+r.full_header.length),r.full_header);
  eq(label+".header_hash",pin(r.full_header),r.header_identity);eq(label+".declaration_hash",pin(r.full_declaration),r.declaration_identity);
  eq(label+".byte_start",pin(s.full_source_utf8.slice(0,r.source_start_utf16)).bytes,r.source_start_byte);
  eq(label+".byte_end",pin(s.full_source_utf8.slice(0,r.source_end_utf16)).bytes,r.source_end_byte);
 }
 for(const r of C.contracts){const s=owners.get(r.module);ck("contract."+r.qualified_name+".owner",!!s);if(s)extents("contract."+r.qualified_name,r,s);ck("contract."+r.qualified_name+".public",r.private!==true);eq("contract."+r.qualified_name+".current_owner",r.current_qualification,nm.get(r.module).qualification);}
 eq("SDK.release",S.release,"Lean v4.19.0");eq("SDK.contract_count",S.contracts.length,21);eq("SDK.whole_owner_count",S.whole_sources.length,7);
 const sm=new Map(S.whole_sources.map(s=>[s.module,s]));
 for(const s of S.whole_sources){eq("SDK.owner."+s.module+".whole_hash",pin(s.full_source_utf8),s.source);ck("SDK.owner."+s.module+".official419",/^https:\/\/(?:raw\.githubusercontent\.com\/leanprover\/lean4\/v4\.19\.0|github\.com\/leanprover\/lean4\/blob\/v4\.19\.0)\//.test(s.official_url));}
 for(const r of S.contracts){const s=sm.get(r.module);ck("SDK."+r.qualified_name+".owner",!!s);if(s)extents("SDK."+r.qualified_name,r,s);}
 for(const b of S.generated_declaration_bindings){const r=S.contracts[b.contract_index];ck("generated."+b.name+".owner",!!r&&r.qualified_name===b.owner);if(r){eq("generated."+b.name+".source",b.source,r.source);eq("generated."+b.name+".owner_header",b.owner_header,r.full_header);}}
 for(const r of S.default_import_route.whole_route_sources)eq("SDK.default."+r.module+".whole_hash",pin(r.full_source_utf8),r.source);
 const ob=S.inherited_Omega_SDK.full_boundary;
 eq("SDK.Omega.module",ob.module,"Lean.Elab.Tactic.Omega");eq("SDK.Omega.whole_hash",pin(ob.full_source_utf8),ob.source);eq("SDK.Omega.release",S.inherited_Omega_SDK.release,"Lean v4.19.0");
 eq("reuse.literal_private_count",R.literal_private_adapters.length,3);eq("reuse.direct_public_count",R.direct_public_uses.length,6);
 for(const r of R.literal_private_adapters){const n=nm.get(r.module);eq("reuse."+r.name+".complete_donor",n.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);eq("reuse."+r.name+".complete_target",source.slice(r.target_start_utf16,r.target_end_utf16),r.full_declaration);eq("reuse."+r.name+".hash",pin(r.full_declaration),r.declaration_identity);eq("reuse."+r.name+".donor_pin",n.source,r.source);}
 for(const r of R.direct_public_uses){const c=C.contracts.find(c=>c.qualified_name===r.qualified_name);ck("reuse."+r.name+".public_contract",!!c);if(c){eq("reuse."+r.name+".source",r.source,c.source);eq("reuse."+r.name+".complete_header",r.full_header,c.full_header);}}
 eq("addition.complete_source",A.after.source_utf8,source);eq("addition.complete_driver",A.after.driver_utf8,driver);eq("addition.source_pin",A.after.source,sub.source);eq("addition.driver_pin",A.after.driver,sub.driver);eq("addition.no_source_or_driver_amendments",[A.source_amendments,A.driver_amendments],[0,0]);
 eq("body_review.whole_hash",pin(I.body_review.full_utf8),I.body_review.pin);
 const br=JSON.parse(I.body_review.full_utf8);
 eq("body_review.closed47",[br.comparisons,br.findings.length],[47,0]);eq("body_review.eight_topics",br.mathematical_topics.length,8);eq("body_review.source",br.subject.source,sub.source);eq("body_review.driver",br.subject.driver,sub.driver);
 ck("scope.exact_next_phase_including_endpoint",source.includes("hNonzero (j+1) (by omega)"));
 ck("scope.original_two_paths_retained",source.includes("PairPath (e j hj).port [q] [18-q] u")&&source.includes("PairPath u R Y (e j hj).finish"));
 ck("scope.attained_stock_one_is_a_premise",source.includes("(hAttained : ∃ r : Nat, r ≤ p ∧"));
 eq("scope.no_native_call",W.execution.native_invocations,0);eq("scope.no_endpoint_call",W.execution.original_endpoint_requests,0);
 return {schema:"P196_SCALAR_CONTACT_CENTER_COMPLETE_STATIC_CHECKS_V1",subject:sub,comparisons:checks.length,checks,findings:checks.filter(c=>!c.ok),native_invocations:0,source_compiler_invocations:0,imported_driver_invocations:0,grid_evaluations:0,original_endpoint_requests:0,ref_mutations:0};
}
