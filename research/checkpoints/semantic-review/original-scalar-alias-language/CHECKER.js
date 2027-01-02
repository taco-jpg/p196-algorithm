function checkScalarAliasLanguage(I,H){
 const checks=[],cache=new Map();
 const pin=s=>{if(!cache.has(s))cache.set(s,H.textPin(s));return cache.get(s);};
 const ck=(name,ok)=>checks.push({name,ok:ok===true});
 const eq=(name,a,b)=>ck(name,H.equal(a,b));
 const norm=s=>s.replace(/\s+/g," ").trim();
 const imports=s=>[...H.maskLean(s).matchAll(/^\s*import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);
 const audits=s=>[...s.matchAll(/^#print axioms ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]);
 const sub=I.subject,source=I.source.full_utf8,driver=I.driver.full_utf8;
 const D=I.docs.DECLARATIONS,T=I.docs.TYPES,C=I.docs.CONTRACTS,S=I.docs.SDK,G=I.docs.CLOSURE,Q=I.docs.QUALIFICATION,R=I.docs.REUSE,A=I.docs.ADDITION,B=I.docs.BODY_SCOPE,W=I.docs.WORK;
 const own=H.contractDeclarations(source);
 eq("subject.source",pin(source),sub.source);eq("subject.driver",pin(driver),sub.driver);
 eq("source.pin",I.source.pin,sub.source);eq("driver.pin",I.driver.pin,sub.driver);
 eq("source.sole_import",imports(source),["P196.OriginalMotifScalarRightStockPositive"]);
 eq("driver.sole_import",imports(driver),[sub.module]);
 eq("source.declaration_count",own.length,16);eq("source.private_count",own.filter(d=>d.private).length,14);eq("source.public_count",own.filter(d=>!d.private).length,2);
 ck("source.no_admission_or_alternate_evaluator",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(H.maskLean(source+"\n"+driver)));
 ck("source.finite_resource_settings",!/\b(?:maxRecDepth|maxHeartbeats)\s+0\b/.test(H.maskLean(source+"\n"+driver)));
 eq("source.ordered_audits",audits(source),T.ordered_axiom_audits);eq("driver.ordered_audits",audits(driver),T.ordered_axiom_audits);
 eq("types.count",T.types.length,2);eq("audits.count",T.ordered_axiom_audits.length,2);
 for(const [k,d]of Object.entries(I.docs)){
  eq("doc."+k+".whole_identity",pin(JSON.stringify(d,null,2)+"\n"),I.document_pins[k]);
  if(d.subject){eq("doc."+k+".source",d.subject.source,sub.source);eq("doc."+k+".driver",d.subject.driver,sub.driver);}
 }
 function extents(label,r,s){
  eq(label+".source",r.source,s.source);
  eq(label+".whole_extent",s.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);
  eq(label+".header_extent",s.full_source_utf8.slice(r.source_start_utf16,r.source_start_utf16+r.full_header.length),r.full_header);
  eq(label+".header_identity",pin(r.full_header),r.header_identity);eq(label+".declaration_identity",pin(r.full_declaration),r.declaration_identity);
  eq(label+".byte_start",pin(s.full_source_utf8.slice(0,r.source_start_utf16)).bytes,r.source_start_byte);
  eq(label+".byte_end",pin(s.full_source_utf8.slice(0,r.source_end_utf16)).bytes,r.source_end_byte);
 }
 eq("declarations.whole_source",D.full_source_utf8,source);
 eq("declarations.complete_names",D.declarations.map(d=>d.name),own.map(d=>d.name));
 for(const r of D.declarations){
  extents("decl."+r.name,r,{source:sub.source,full_source_utf8:source});
  const p=own.find(d=>d.name===r.name);eq("decl."+r.name+".header_parser",r.full_header,p.full_header);eq("decl."+r.name+".private",r.private,p.private);
 }
 eq("types.whole_driver",T.full_driver_utf8,driver);
 for(const t of T.types){
  const d=D.declarations.find(r=>r.qualified_name===t.qualified_name);
  ck("type."+t.name+".public_decl",!!d&&!d.private);if(!d)continue;
  eq("type."+t.name+".source_header",t.complete_source_type,d.full_header);
  eq("type."+t.name+".full_forall",norm(t.complete_imported_type),norm(H.typeFromHeader(d.full_header)));
  eq("type."+t.name+".example_extent",driver.slice(t.driver_start_utf16,t.driver_end_utf16),t.complete_imported_example);
  const m=/^example\s*:\s*([\s\S]*?)\s*:=\s*\n\s*@([A-Za-z0-9_.]+)$/.exec(t.complete_imported_example);
  ck("type."+t.name+".explicit_example",!!m);
  if(m){eq("type."+t.name+".actual_type",norm(m[1]),norm(t.complete_imported_type));eq("type."+t.name+".callee",m[2],t.qualified_name);}
  eq("type."+t.name+".type_identity",pin(t.complete_imported_type),t.type_identity);eq("type."+t.name+".example_identity",pin(t.complete_imported_example),t.example_identity);eq("type."+t.name+".audit",t.axiom_audit,t.qualified_name);
 }
 for(const [k,w]of Object.entries(I.authority_records)){eq("authority."+k+".hash",pin(w.full_utf8),w.pin);eq("authority."+k+".pin",w.pin,I.authority[k]);}
 const P=JSON.parse(I.authority_records.providers.full_utf8).providers,rat=JSON.parse(I.authority_records.ratification.full_utf8);
 eq("authority.providers195",P.length,195);eq("authority.current1130",JSON.parse(I.authority_records.current.full_utf8).count,1130);
 eq("authority.ratification",{providers:I.authority.providers,current:I.authority.current,adoption:I.authority.adoption},rat.actual_authority);
 eq("closure.authority",G.current_authority,I.authority);eq("qualification.authority",Q.current_authority,I.authority);eq("contracts.authority",C.current_authority,I.authority);
 const nm=new Map(G.nodes.map(n=>[n.module,n])),pos=new Map(G.topological_order.map((m,i)=>[m,i])),pe=[],se=[];
 eq("closure.unique_nodes",nm.size,G.nodes.length);eq("closure.node_order",G.nodes.map(n=>n.module),G.topological_order);
 eq("closure.counts",G.counts,{qualified_parents:39,pending_parents:0,own:1,total:40});eq("closure.nodes40",G.nodes.length,40);
 for(const n of G.nodes){
  eq("node."+n.module+".source_hash",pin(n.full_source_utf8),n.source);eq("node."+n.module+".imports",imports(n.full_source_utf8),n.imports);
  for(const m of n.imports){(m.startsWith("P196.")?pe:se).push({from:n.module,to:m});if(m.startsWith("P196.")){ck("edge."+n.module+"."+m+".present",nm.has(m));ck("edge."+n.module+"."+m+".topological",pos.get(m)<pos.get(n.module));}else ck("SDK.import."+m,["Std","Lean.Elab.Tactic.Omega"].includes(m));}
  const i=P.findIndex(r=>r.module===n.module);
  if(n.module===sub.module){eq("own.source",n.source,sub.source);eq("own.status",n.status,"SOURCE_ONLY_UNCOMPILED");ck("own.unadmitted",i<0&&n.object===null);}
  else{
   eq("node."+n.module+".status",n.status,"QUALIFIED_ACTUAL195");ck("node."+n.module+".module_found",i>=0);
   if(i>=0){eq("node."+n.module+".admitted_source",n.source,P[i].source);eq("node."+n.module+".admitted_object",n.object,P[i].object);eq("node."+n.module+".authority",n.qualification.authority,I.authority.providers);eq("node."+n.module+".provider_index",n.qualification.provider_index,i);eq("node."+n.module+".provider_path",n.qualification.path,"providers["+i+"]");}
  }
 }
 eq("closure.exact_project_edges",G.edges,pe);eq("closure.exact_standard_edges",G.standard_edges,se);
 eq("qualification.qualified39",Q.qualified_imports.length,39);eq("qualification.pending0",Q.pending_imports.length,0);
 for(const r of Q.qualified_imports){const i=P.findIndex(p=>p.module===r.module);ck("qualification."+r.module+".module_found",i>=0);if(i>=0){eq("qualification."+r.module+".whole_provider_scope",r.complete_provider_record,P[i]);eq("qualification."+r.module+".source",r.source,P[i].source);eq("qualification."+r.module+".object",r.object,P[i].object);eq("qualification."+r.module+".closure_binding",r.qualification,nm.get(r.module).qualification);}}
 const owners=new Map(C.whole_sources.map(s=>[s.module,s]));
 eq("contracts.count",C.contracts.length,25);eq("contracts.whole_owners",C.whole_sources.length,10);
 for(const s of C.whole_sources){eq("owner."+s.module+".hash",pin(s.full_source_utf8),s.source);eq("owner."+s.module+".closure_source",s.source,nm.get(s.module).source);eq("owner."+s.module+".closure_text",s.full_source_utf8,nm.get(s.module).full_source_utf8);}
 for(const r of C.contracts){const s=owners.get(r.module);ck("contract."+r.qualified_name+".owner",!!s);if(s)extents("contract."+r.qualified_name,r,s);ck("contract."+r.qualified_name+".public",r.private!==true);eq("contract."+r.qualified_name+".qualified_owner",r.current_qualification,nm.get(r.module).qualification);}
 const sm=new Map(S.whole_sources.map(s=>[s.module,s]));
 eq("SDK.release",S.release,"Lean v4.19.0");eq("SDK.contracts38",S.contracts.length,38);eq("SDK.owners10",S.whole_sources.length,10);eq("SDK.generated7",S.generated_declaration_bindings.length,7);
 for(const s of S.whole_sources){eq("SDK.owner."+s.module+".hash",pin(s.full_source_utf8),s.source);ck("SDK.owner."+s.module+".official419",/^https:\/\/(?:raw\.githubusercontent\.com\/leanprover\/lean4\/v4\.19\.0|github\.com\/leanprover\/lean4\/blob\/v4\.19\.0)\//.test(s.official_url));}
 for(const r of S.contracts){const s=sm.get(r.module);ck("SDK."+r.qualified_name+".owner",!!s);if(s)extents("SDK."+r.qualified_name,r,s);}
 for(const b of S.generated_declaration_bindings){const r=S.contracts[b.contract_index];ck("SDK.generated."+b.name+".owner",!!r&&r.qualified_name===b.owner);if(r){eq("SDK.generated."+b.name+".source",b.source,r.source);eq("SDK.generated."+b.name+".owner_header",b.owner_header,r.full_header);}}
 for(const s of S.default_import_route.whole_route_sources)eq("SDK.default."+s.module+".hash",pin(s.full_source_utf8),s.source);
 const omega=S.inherited_Omega_SDK.full_boundary;
 eq("SDK.Omega.module",omega.module,"Lean.Elab.Tactic.Omega");eq("SDK.Omega.hash",pin(omega.full_source_utf8),omega.source);eq("SDK.Omega.release",S.inherited_Omega_SDK.release,"Lean v4.19.0");
 eq("reuse.qualified_literals8",R.literal_private_adapters.length,8);eq("reuse.external_literal1",R.external_literal_private_adapters.length,1);eq("reuse.adapted2",R.adapted_fragments.length,2);eq("reuse.direct_public6",R.direct_public_uses.length,6);
 for(const r of R.literal_private_adapters){const n=nm.get(r.module);ck("reuse."+r.name+".qualified_donor",!!n&&n.status==="QUALIFIED_ACTUAL195");if(n){eq("reuse."+r.name+".whole_donor",n.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);eq("reuse."+r.name+".donor_source",n.source,r.source);eq("reuse."+r.name+".qualification",n.qualification,r.qualification);}eq("reuse."+r.name+".whole_target",source.slice(r.target_start_utf16,r.target_end_utf16),r.full_declaration);eq("reuse."+r.name+".declaration_hash",pin(r.full_declaration),r.declaration_identity);}
 for(const r of R.external_literal_private_adapters){
  eq("external."+r.name+".whole_source",pin(r.full_source_utf8),r.source);eq("external."+r.name+".donor_extent",r.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);eq("external."+r.name+".target_extent",source.slice(r.target_start_utf16,r.target_end_utf16),r.full_declaration);eq("external."+r.name+".declaration_hash",pin(r.full_declaration),r.declaration_identity);
  eq("external."+r.name+".status",r.status,"REVIEWED_SOURCE_ONLY_DONOR_NO_NATIVE_CREDIT");ck("external."+r.name+".outside_import_cone",!nm.has(r.module));ck("external."+r.name+".no_private_import",!source.includes("import "+r.module));
 }
 for(const r of R.direct_public_uses){const c=C.contracts.find(c=>c.qualified_name===r.qualified_name);ck("public_use."+r.name+".contract",!!c);if(c){eq("public_use."+r.name+".source",r.source,c.source);eq("public_use."+r.name+".header",r.full_header,c.full_header);}}
 for(const r of R.adapted_fragments){const n=nm.get(r.donor_module);ck("adapted."+r.name+".qualified_donor",!!n&&n.status==="QUALIFIED_ACTUAL195");if(n)eq("adapted."+r.name+".source",n.source,r.donor_source);ck("adapted."+r.name+".change_explicit",typeof r.change==="string"&&r.change.length>40);}
 eq("addition.whole_source",A.after.source_utf8,source);eq("addition.whole_driver",A.after.driver_utf8,driver);eq("addition.source",A.after.source,sub.source);eq("addition.driver",A.after.driver,sub.driver);
 eq("initial_packet.hash",pin(I.initial_packet.full_utf8),I.initial_packet.pin);
 const first=JSON.parse(I.initial_packet.full_utf8);
 eq("initial_packet.driver_literal",first.full_driver_utf8,driver);
 eq("inverse.whole_hash",pin(I.source_inverse.full_utf8),I.source_inverse.pin);
 const inv=JSON.parse(I.source_inverse.full_utf8),old=inv.before_utf8;
 eq("inverse.before_identity",pin(old),inv.before);eq("inverse.after_identity",pin(inv.after_utf8),inv.after);eq("inverse.current_source",inv.after_utf8,source);eq("inverse.first_source",first.full_source_utf8,old);eq("inverse.exact_two_regions",inv.ordered_edits.length,2);
 let forward=old;
 for(const [i,e]of inv.ordered_edits.entries()){
  eq("inverse.edit"+i+".before_extent",forward.slice(e.at_utf16,e.at_utf16+e.before.length),e.before);
  eq("inverse.edit"+i+".literal_before",e.before,"        rw [hPort, hGrowth]\n        decide");
  eq("inverse.edit"+i+".literal_after",e.after,"        rw [hPort, hGrowth]\n        unfold AliasLedger scalarPort\n        decide");
  forward=forward.slice(0,e.at_utf16)+e.after+forward.slice(e.at_utf16+e.before.length);
 }
 eq("inverse.forward_whole",forward,source);
 let reverse=source;
 for(const e of [...inv.ordered_edits].reverse()){eq("inverse.reverse_extent"+e.at_utf16,reverse.slice(e.at_utf16,e.at_utf16+e.after.length),e.after);reverse=reverse.slice(0,e.at_utf16)+e.before+reverse.slice(e.at_utf16+e.after.length);}
 eq("inverse.reverse_whole",reverse,old);
 eq("inverse.all_headers_literal",H.contractDeclarations(old).map(d=>d.full_header),own.map(d=>d.full_header));
 for(const d of own.filter(d=>d.name!=="scalar_alias_language_growth_zero")){eq("inverse.other_body."+d.name,H.contractDeclarations(old).find(o=>o.name===d.name).full_declaration,d.full_declaration);}
 eq("scope.eight_topics",B.mathematical_topics.length,8);
 eq("scope.source_only",B.status,"AUTHOR_SCOPE_SOURCE_ONLY_UNCOMPILED");
 ck("scope.actual_transition_ledger",source.includes("(he : Transition s r t)")&&source.includes("s.delay = Int.ofNat (d - s.low + s.high)"));
 ck("scope.original_complete_suffix",source.includes("e.suffix hLedger hInput"));
 ck("scope.original_terminal",source.includes("hEnd e.terminal hC"));
 ck("scope.original_full_return",source.includes("(hreturn : f p = f 0)"));
 ck("scope.remaining_segment",source.includes("zero_defect_path (p-(j+1)) F E hne hz0"));
 ck("scope.exact_wrap_index",source.includes("have hindex : (j+1)+(p-(j+1)) = p := by omega"));
 ck("scope.no_actual196_claim",!T.types.some(t=>/orbit\s*196|decimal196|Candidate/.test(t.complete_imported_type)));
 for(const [k,v]of Object.entries(W.execution))eq("execution."+k,v,0);
 return {schema:"P196_SCALAR_ALIAS_LANGUAGE_COMPLETE_STATIC_CHECKS_V1",subject:sub,comparisons:checks.length,checks,findings:checks.filter(c=>!c.ok),native_invocations:0,source_compiler_invocations:0,imported_driver_invocations:0,grid_evaluations:0,original_endpoint_requests:0,ref_mutations:0};
}