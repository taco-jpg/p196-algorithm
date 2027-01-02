function checkScalarSuffixCycleRepairPacket(I,H){
 const checks=[],cache=new Map(),pin=s=>{if(!cache.has(s))cache.set(s,H.textPin(s));return cache.get(s);};
 const ck=(name,condition)=>checks.push({name,ok:condition===true}),eq=(name,a,b)=>ck(name,H.equal(a,b)),norm=s=>s.replace(/\s+/g," ").trim();
 const sub=I.subject,source=I.source.full_utf8,driver=I.driver.full_utf8,E=I.expected;
 const D=I.docs.DECLARATIONS,T=I.docs.TYPES,C=I.docs.CONTRACTS,S=I.docs.SDK,G=I.docs.CLOSURE,Q=I.docs.QUALIFICATION,R=I.docs.REUSE,A=I.docs.ADDITION,W=I.docs.WORK,B=I.docs.BODY_REVIEW;
 const own=H.contractDeclarations(source),audits=s=>[...s.matchAll(/^#print axioms ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]);
 eq("source.complete_identity",pin(source),sub.source);eq("driver.complete_identity",pin(driver),sub.driver);
 eq("source.input_pin",I.source.pin,sub.source);eq("driver.input_pin",I.driver.pin,sub.driver);
 eq("Root.packet.hash",pin(I.original_packet.full_utf8),I.original_packet.pin);
 const root=JSON.parse(I.original_packet.full_utf8);
 eq("Root.whole_source_literal",root.source.full_utf8,source);eq("Root.whole_driver_literal",root.driver.full_utf8,driver);
 eq("Root.source_pin",root.source.pin,sub.source);eq("Root.driver_pin",root.driver.pin,sub.driver);
 eq("source.complete_declaration_count",own.length,E.declarations);eq("source.private_count",own.filter(d=>d.private).length,E.private);eq("source.public_count",own.filter(d=>!d.private).length,E.public);
 ck("source.no_admission_or_alternate_evaluator",!(/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(H.maskLean(source+"\n"+driver))));
 ck("source.no_unbounded_resource_option",!(/\b(?:maxRecDepth|maxHeartbeats)\s+0\b/.test(H.maskLean(source+"\n"+driver))));
 eq("driver.sole_import",[...H.maskLean(driver).matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]),[sub.module]);
 eq("source.ordered_audits",audits(source),T.ordered_axiom_audits);eq("driver.ordered_audits",audits(driver),T.ordered_axiom_audits);
 eq("type.count",T.types.length,2);eq("audit.count",T.ordered_axiom_audits.length,2);
 for(const [k,doc]of Object.entries(I.docs)){
  eq("document."+k+".hash",pin(JSON.stringify(doc,null,2)+"\n"),I.document_pins[k]);
  if(doc.subject){eq("document."+k+".source",doc.subject.source,sub.source);eq("document."+k+".driver",doc.subject.driver,sub.driver);}
 }
 eq("declarations.whole_source",D.full_source_utf8,source);eq("declarations.complete_names",D.declarations.map(d=>d.name),own.map(d=>d.name));
 function extents(label,r,s){
  eq(label+".source",r.source,s.source);eq(label+".full_extent",s.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);
  eq(label+".header_extent",s.full_source_utf8.slice(r.source_start_utf16,r.source_start_utf16+r.full_header.length),r.full_header);
  eq(label+".header_hash",pin(r.full_header),r.header_identity);eq(label+".declaration_hash",pin(r.full_declaration),r.declaration_identity);
  eq(label+".byte_start",pin(s.full_source_utf8.slice(0,r.source_start_utf16)).bytes,r.source_start_byte);
  eq(label+".byte_end",pin(s.full_source_utf8.slice(0,r.source_end_utf16)).bytes,r.source_end_byte);
 }
 for(const d of D.declarations){const p=own.find(x=>x.name===d.name);extents("decl."+d.name,d,{source:sub.source,full_source_utf8:source});eq("decl."+d.name+".private",d.private,p.private);eq("decl."+d.name+".parser_header",d.full_header,p.full_header);eq("decl."+d.name+".parser_body",d.full_declaration,p.full_declaration);}
 eq("types.whole_driver",T.full_driver_utf8,driver);
 for(const t of T.types){
  const d=D.declarations.find(x=>x.qualified_name===t.qualified_name);
  ck("type."+t.name+".public_declaration",!!d&&!d.private);if(!d)continue;
  eq("type."+t.name+".source_header",t.complete_source_type,d.full_header);
  if(t.name==="SuffixEdge"){eq("type.SuffixEdge.exact_nondependent_header",d.full_header,"def SuffixEdge (a b : Frame) (growth gain : Nat) : Prop");eq("type.SuffixEdge.full_curried_type",norm(t.complete_imported_type),"Frame → Frame → Nat → Nat → Prop");}else eq("type."+t.name+".source_forall",norm(t.complete_imported_type),norm(H.typeFromHeader(d.full_header)));
  eq("type."+t.name+".example_extent",driver.slice(t.driver_start_utf16,t.driver_end_utf16),t.complete_imported_example);
  const at=t.complete_imported_example.indexOf(" :=");
  ck("type."+t.name+".explicit_forall_example",at>0&&t.complete_imported_example.startsWith("example : "));
  if(at>0){
   const actual=t.complete_imported_example.slice("example : ".length,at);
   eq("type."+t.name+".actual_complete_example_type",norm(actual),norm(t.complete_imported_type));
   eq("type."+t.name+".whole_application",norm(t.complete_imported_example.slice(at)),":= "+t.name);ck("type."+t.name+".namespace_open",driver.includes(sub.namespace));
  }
  eq("type."+t.name+".hash",pin(t.complete_imported_type),t.type_identity);eq("type."+t.name+".example_hash",pin(t.complete_imported_example),t.example_identity);eq("type."+t.name+".audit",t.axiom_audit,t.qualified_name);
 }
 for(const[k,w]of Object.entries(I.authority_records)){eq("authority."+k+".whole_hash",pin(w.full_utf8),w.pin);eq("authority."+k+".pin",w.pin,I.authority[k]);}
 const P=JSON.parse(I.authority_records.providers.full_utf8).providers,rat=JSON.parse(I.authority_records.ratification.full_utf8);
 eq("authority.provider_count",P.length,203);eq("authority.ratification_actual",{providers:I.authority.providers,current:I.authority.current,adoption:I.authority.adoption},rat.actual_authority);
 eq("authority.current_count",JSON.parse(I.authority_records.current.full_utf8).count,1146);
 eq("closure.current_authority",G.current_authority,I.authority);eq("qualification.current_authority",Q.current_authority,I.authority);
 const nm=new Map(G.nodes.map(n=>[n.module,n])),pos=new Map(G.topological_order.map((m,i)=>[m,i])),expectedEdges=[],expectedStd=[];
 eq("closure.unique_nodes",nm.size,G.nodes.length);eq("closure.node_count",G.nodes.length,E.total);eq("closure.node_order",G.nodes.map(n=>n.module),G.topological_order);
 for(const n of G.nodes){
  eq("node."+n.module+".whole_source_hash",pin(n.full_source_utf8),n.source);
  const imports=[...H.maskLean(n.full_source_utf8).matchAll(/^\s*import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);
  eq("node."+n.module+".imports",imports,n.imports);
  for(const m of imports){(m.startsWith("P196.")?expectedEdges:expectedStd).push({from:n.module,to:m});if(m.startsWith("P196.")){ck("edge."+n.module+"."+m+".present",nm.has(m));ck("edge."+n.module+"."+m+".ordered",pos.get(m)<pos.get(n.module));}else ck("SDK.edge."+m,["Std","Lean.Elab.Tactic.Omega"].includes(m));}
  const i=P.findIndex(r=>r.module===n.module);
  if(n.status==="QUALIFIED_ACTUAL203"){
   ck("node."+n.module+".qualified",i>=0);
   if(i>=0){eq("node."+n.module+".source",n.source,P[i].source);eq("node."+n.module+".object",n.object,P[i].object);eq("node."+n.module+".authority",n.qualification.authority,I.authority.providers);eq("node."+n.module+".provider_index",n.qualification.provider_index,i);eq("node."+n.module+".provider_path",n.qualification.path,"providers["+i+"]");}
  }else{
   ck("node."+n.module+".no_native_admission",i<0&&n.object===null);
   if(n.module===sub.module)eq("node.own.source",n.source,sub.source);
   else{
    const p=I.parents.find(p=>p.module===n.module);ck("pending."+n.module+".exact_parent",!!p);
    if(p){const api=JSON.parse(p.API.full_utf8),peer=JSON.parse(p.peer.full_utf8);
     eq("pending."+n.module+".source",n.source,api.subject.source);eq("pending."+n.module+".whole_source",n.full_source_utf8,api.subject.full_source_utf8);
     eq("pending."+n.module+".API",n.qualification.API,p.API.pin);eq("pending."+n.module+".peer",n.qualification.peer,p.peer.pin);
     eq("pending."+n.module+".peer_source",peer.subject.source,n.source);eq("pending."+n.module+".peer_driver",peer.subject.driver,api.subject.driver);
     eq("pending."+n.module+".peer_API",peer.subject.API??peer.API,p.API.pin);eq("pending."+n.module+".peer_status",peer.status,"CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE");
     eq("pending."+n.module+".closure",n.qualification.closure,api.dependency_closure.document??api.dependency_closure);
    }
   }
  }
 }
 eq("closure.actual_project_edges",G.edges,expectedEdges);eq("closure.actual_standard_edges",G.standard_edges,expectedStd);
 eq("closure.counts",G.counts,{qualified_parents:E.qualified,pending_parents:E.pending,own:1,total:E.total});
 eq("qualification.qualified_count",Q.qualified_imports.length,E.qualified);eq("qualification.pending_count",Q.pending_imports.length,E.pending);
 for(const r of Q.qualified_imports){const i=P.findIndex(p=>p.module===r.module);ck("qualification."+r.module+".found",i>=0);if(i>=0){eq("qualification."+r.module+".complete_scope",r.complete_provider_record,P[i]);eq("qualification."+r.module+".source",r.source,P[i].source);eq("qualification."+r.module+".object",r.object,P[i].object);eq("qualification."+r.module+".closure",r.qualification,nm.get(r.module).qualification);}}
 for(const p of I.parents){eq("parent."+p.module+".API_hash",pin(p.API.full_utf8),p.API.pin);eq("parent."+p.module+".peer_hash",pin(p.peer.full_utf8),p.peer.pin);}
 eq("project.contract_count",C.contracts.length,E.project_contracts);eq("project.whole_owner_count",C.whole_sources.length,E.project_owners);
 const owners=new Map(C.whole_sources.map(s=>[s.module,s]));
 for(const s of C.whole_sources){eq("owner."+s.module+".whole_hash",pin(s.full_source_utf8),s.source);eq("owner."+s.module+".closure_source",s.source,nm.get(s.module).source);eq("owner."+s.module+".closure_text",s.full_source_utf8,nm.get(s.module).full_source_utf8);}
 for(const r of C.contracts){const s=owners.get(r.module);ck("contract."+r.qualified_name+".owner",!!s);if(s)extents("contract."+r.qualified_name,r,s);ck("contract."+r.qualified_name+".public",r.private!==true);eq("contract."+r.qualified_name+".current_owner",r.current_qualification,nm.get(r.module).qualification);}
 eq("SDK.release",S.release,"Lean v4.19.0");eq("SDK.contract_count",S.contracts.length,S.counts.contracts);eq("SDK.whole_owner_count",S.whole_sources.length,S.counts.whole_sources);
 const sm=new Map(S.whole_sources.map(s=>[s.module,s]));
 for(const s of S.whole_sources){eq("SDK.owner."+s.module+".whole_hash",pin(s.full_source_utf8),s.source);ck("SDK.owner."+s.module+".official419",/^https:\/\/(?:raw\.githubusercontent\.com\/leanprover\/lean4\/v4\.19\.0|github\.com\/leanprover\/lean4\/blob\/v4\.19\.0)\//.test(s.official_url));}
 for(const r of S.contracts){const s=sm.get(r.module);ck("SDK."+r.qualified_name+".owner",!!s);if(s)extents("SDK."+r.qualified_name,r,s);}
 for(const b of S.generated_declaration_bindings){const r=S.contracts[b.contract_index];ck("generated."+b.name+".owner",!!r&&r.qualified_name===b.owner);if(r){eq("generated."+b.name+".source",b.source,r.source);eq("generated."+b.name+".owner_header",b.owner_header,r.full_header);}}
 for(const r of S.default_import_route.whole_route_sources)eq("SDK.default."+r.module+".whole_hash",pin(r.full_source_utf8),r.source);
 const ob=S.inherited_Omega_SDK.full_boundary;
 eq("SDK.Omega.module",ob.module,"Lean.Elab.Tactic.Omega");eq("SDK.Omega.whole_hash",pin(ob.full_source_utf8),ob.source);eq("SDK.Omega.release",S.inherited_Omega_SDK.release,"Lean v4.19.0");
 eq("reuse.literal_private_count",R.literal_private_adapters.length,0);eq("reuse.external_private_count",R.external_literal_private_adapters.length,0);eq("reuse.direct_public_count",R.direct_public_uses.length,5);eq("reuse.new_private_count",R.new_private_helpers.length,18);
 for(const r of R.literal_private_adapters){const owner=nm.get(r.donor_module),d=D.declarations.find(x=>x.name===r.name),donor=H.contractDeclarations(owner.full_source_utf8).find(x=>x.name===r.name);eq("reuse.literal."+r.name+".source",r.donor_source,owner.source);eq("reuse.literal."+r.name+".header",d.full_header,donor.full_header);eq("reuse.literal."+r.name+".body",d.full_declaration,donor.full_declaration);eq("reuse.literal."+r.name+".saved_body",r.full_declaration,d.full_declaration);eq("reuse.literal."+r.name+".current_qualification",r.donor_qualification,owner.qualification);}

 for(const r of R.external_literal_private_adapters){const d=D.declarations.find(x=>x.name===r.name),s=H.contractDeclarations(r.full_donor_source_utf8).find(x=>x.name===r.name);eq("reuse.external."+r.name+".whole_donor",pin(r.full_donor_source_utf8),r.donor_source);eq("reuse.external."+r.name+".literal_header",d.full_header,s.full_header);eq("reuse.external."+r.name+".literal_body",d.full_declaration,s.full_declaration);eq("reuse.external."+r.name+".saved_header",r.full_header,d.full_header);eq("reuse.external."+r.name+".saved_body",r.full_declaration,d.full_declaration);}
 for(const r of R.direct_public_uses){const c=C.contracts.find(c=>c.qualified_name===r.qualified_name);ck("reuse."+r.name+".public_contract",!!c);if(c){eq("reuse."+r.name+".source",r.source,c.source);eq("reuse."+r.name+".complete_header",r.full_header,c.full_header);}}
 for(const r of R.new_private_helpers){const d=D.declarations.find(d=>d.name===r.name);eq("helper."+r.name+".whole_body",r.full_declaration,d.full_declaration);eq("helper."+r.name+".header",r.full_header,d.full_header);}
 eq("addition.complete_source",A.after.source_utf8,source);eq("addition.complete_driver",A.after.driver_utf8,driver);eq("addition.source_pin",A.after.source,sub.source);eq("addition.driver_pin",A.after.driver,sub.driver);eq("addition.no_reviewer_amendment",[A.source_amendments,A.driver_amendments],[3,0]);
 eq("body.review.source",B.subject.source,sub.source);eq("body.review.driver",B.subject.driver,sub.driver);eq("body.review.eight_topics",B.mathematical_topics.length,8);eq("body.review.findings",B.findings,[]);ck("body.review.every_comparison",B.checks.every(c=>c.ok===true));
 eq("history.unchanged_new_source",I.history.kind,"MEASURED_NATIVE39_THREE_TRANSITION_ANNOTATIONS");
 eq("history.source_literal",root.source.full_utf8,source);eq("history.driver_literal",root.driver.full_utf8,driver);
 eq("scope.no_native_call",W.execution.native_invocations,0);eq("scope.no_endpoint_call",W.execution.original_endpoint_requests,0);

 const old=I.history.prior_source.full_utf8,prior=H.contractDeclarations(old),inv=JSON.parse(I.history.source_inverse.full_utf8);
 eq("repair.inverse.whole_hash",pin(I.history.source_inverse.full_utf8),I.history.source_inverse.pin);
 eq("repair.inverse.before",inv.before.full_source_utf8,old);eq("repair.inverse.after",inv.after.full_source_utf8,source);
 eq("repair.inverse.source_before",inv.before.source,I.history.prior_source.pin);eq("repair.inverse.source_after",inv.after.source,sub.source);
 eq("repair.inverse.driver",inv.after.full_driver_utf8,driver);eq("repair.driver_literal",I.history.prior_driver.full_utf8,driver);
 eq("repair.regions",inv.edits.length,3);eq("repair.original_lines",inv.edits.map(e=>e.original_line),[75,87,99]);
 let forward=old,back=source;
 for(const e of [...inv.edits].reverse()){eq("repair.before_region."+e.ordinal,old.slice(e.before_start_utf16,e.before_end_utf16),e.before);eq("repair.after_region."+e.ordinal,source.slice(e.after_start_utf16,e.after_end_utf16),e.after);forward=forward.slice(0,e.before_start_utf16)+e.after+forward.slice(e.before_end_utf16);back=back.slice(0,e.after_start_utf16)+e.before+back.slice(e.after_end_utf16);}
 eq("repair.forward",forward,source);eq("repair.backward",back,old);
 eq("repair.changed_declarations",own.filter((d,i)=>d.full_declaration!==prior[i].full_declaration).map(d=>d.name),["cycle_edge_4","cycle_edge_6","cycle_edge_8"]);
 for(let i=0;i<own.length;i++)eq("repair.literal_header."+own[i].name,own[i].full_header,prior[i].full_header);
 for(const t of T.types)eq("repair.current_type_provenance."+t.name,t.source,sub.source);
 eq("repair.diagnostic.hash",pin(I.history.diagnostic.full_utf8),I.history.diagnostic.pin);
 ck("repair.diagnostic.three_sites",[75,87,99].every(l=>I.history.diagnostic.full_utf8.includes("lean:"+l+":65: error: expected type must not contain meta variables")));
 eq("repair.old_source_status",I.history.old_native_status,"CONSUMED_SOURCE_REJECTED");eq("repair.current_source_status",I.history.new_native_status,"SOURCE_ONLY_UNCOMPILED_FRESH");

 return {schema:"P196_ROOT_SCALAR_CONSUMER_COMPLETE_STATIC_CHECKS_V1",subject:sub,comparisons:checks.length,checks,findings:checks.filter(c=>!c.ok),native_invocations:0,source_compiler_invocations:0,imported_driver_invocations:0,grid_evaluations:0,original_endpoint_requests:0,ref_mutations:0};
}