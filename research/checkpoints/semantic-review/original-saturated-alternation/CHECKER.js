function checkSaturatedAlternation(I,H){
 const checks=[],findings=[],eq=(name,a,b)=>{const r={name,pass:H.equal(a,b)};checks.push(r);if(!r.pass)findings.push(r);},yes=(name,v)=>eq(name,!!v,true);
 for(const [k,w]of Object.entries(I))if(w&&w.pin&&typeof w.raw==="string")eq("whole."+k,H.textPin(w.raw),w.pin);
 const S=I.source.raw,D=I.driver.raw,A=JSON.parse(I.declarations.raw),T=JSON.parse(I.types.raw),C=JSON.parse(I.contracts.raw),K=JSON.parse(I.SDK.raw),L=JSON.parse(I.closure.raw),Q=JSON.parse(I.qualification.raw);
 const M="P196.OriginalMotifSaturatedAlternation",parsed=H.contractDeclarations(S),pub=A.declarations.filter(d=>!d.private);
 eq("subject.declarations.source",A.source,I.source.pin);eq("subject.types.source",T.source,I.source.pin);eq("subject.types.driver",T.driver,I.driver.pin);
 eq("own.count",A.declarations.length,16);eq("public.count",pub.length,7);eq("parsed.count",parsed.length,16);
 for(let i=0;i<A.declarations.length;i++){
  const a=A.declarations[i],p=parsed[i],header=p.full_declaration.slice(0,p.full_declaration.indexOf(" := by"));
  eq("own."+i+".name",a.name,p.name);eq("own."+i+".body",a.full_declaration,p.full_declaration);eq("own."+i+".header",a.full_header,header);eq("own."+i+".source",a.source,I.source.pin);
  eq("own."+i+".slice",S.slice(a.source_start_utf16,a.source_end_utf16),a.full_declaration);eq("own."+i+".byte_start",a.source_start_byte,H.utf8(S.slice(0,a.source_start_utf16)).length);eq("own."+i+".byte_end",a.source_end_byte,H.utf8(S.slice(0,a.source_end_utf16)).length);
  eq("own."+i+".header_identity",H.textPin(a.full_header),a.header_identity);eq("own."+i+".body_identity",H.textPin(a.full_declaration),a.declaration_identity);
 }
 eq("driver.whole",T.full_driver_utf8,D);eq("type.count",T.types.length,pub.length);
 const sourceAudits=[...S.matchAll(/^#print axioms ([^\r\n]+)/gm)].map(x=>x[1]),driverAudits=[...D.matchAll(/^#print axioms ([^\r\n]+)/gm)].map(x=>x[1]);
 const audits=pub.map(x=>x.qualified_name);eq("audits.source",sourceAudits,audits);eq("audits.driver",driverAudits,audits);eq("audits.types",T.ordered_audits,audits);
 for(let i=0;i<T.types.length;i++){const t=T.types[i],d=pub[i],ty=H.typeFromHeader(d.full_header);
  eq("type."+i+".header",t.complete_source_type,d.full_header);eq("type."+i+".quantified",t.declaration_quantified_type,ty);eq("type."+i+".imported",t.complete_imported_type,ty);eq("type."+i+".source",t.source,I.source.pin);
  eq("type."+i+".source_slice",S.slice(t.source_start_utf16,t.source_end_utf16),d.full_header);eq("type."+i+".driver_slice",D.slice(t.driver_start_utf16,t.driver_end_utf16),t.complete_imported_example);
  eq("type."+i+".example","example : "+ty+" :=\n  "+d.qualified_name,t.complete_imported_example);
  eq("type."+i+".header_pin",H.textPin(t.complete_source_type),t.source_type_identity);eq("type."+i+".type_pin",H.textPin(ty),t.type_identity);eq("type."+i+".example_pin",H.textPin(t.complete_imported_example),t.example_identity);
  eq("type."+i+".source_end_byte",t.source_end_byte,H.utf8(S.slice(0,t.source_end_utf16)).length);eq("type."+i+".driver_end_byte",t.driver_end_byte,H.utf8(D.slice(0,t.driver_end_utf16)).length);
 }
 for(const [label,doc]of[["project",C],["SDK",K]]){
  for(let i=0;i<doc.whole_sources.length;i++){const o=doc.whole_sources[i];eq(label+".owner."+i,H.textPin(o.full_source_utf8),o.source);}
  for(let i=0;i<doc.contracts.length;i++){const c=doc.contracts[i],o=doc.whole_sources.find(x=>x.source.git_blob===c.source.git_blob);yes(label+"."+i+".owner",o);if(!o)continue;
   eq(label+"."+i+".slice",o.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);yes(label+"."+i+".header",c.full_declaration.startsWith(c.full_header));eq(label+"."+i+".header_pin",H.textPin(c.full_header),c.header_identity);eq(label+"."+i+".decl_pin",H.textPin(c.full_declaration),c.declaration_identity);eq(label+"."+i+".byte_start",H.utf8(o.full_source_utf8.slice(0,c.source_start_utf16)).length,c.source_start_byte);eq(label+"."+i+".byte_end",H.utf8(o.full_source_utf8.slice(0,c.source_end_utf16)).length,c.source_end_byte);
  }
 }
 eq("project.count",C.contracts.length,34);eq("SDK.count",K.contracts.length,52);eq("SDK.release",K.release,"Lean v4.19.0");
 for(const b of K.generated_declaration_bindings){const c=K.contracts[b.contract_index];yes("SDK.generated."+b.name,!!c);if(c){eq("SDK.generated."+b.name+".parent",b.parent,c.qualified_name);eq("SDK.generated."+b.name+".source",b.source,c.source);}}
 const expectedImports=["P196.SaturatedProfile.WholeWordBridge","P196.OriginalMotifScalarBoundaryLift"];
 eq("source.imports",[...S.matchAll(/^import (.+)$/gm)].map(x=>x[1]),expectedImports);
 eq("closure.count",L.nodes.length,7);eq("closure.pending",L.reviewed_pending_parents,[]);eq("qualification.pending",Q.pending_imports,[]);eq("qualification.own",Q.own_native_qualification,false);
 for(let i=0;i<L.nodes.length;i++){const n=L.nodes[i];eq("closure."+i+".identity",H.textPin(n.full_source_utf8),n.source);eq("closure."+i+".imports",[...n.full_source_utf8.matchAll(/^import (.+)$/gm)].map(x=>x[1]),n.imports);
  if(n.module===M){eq("closure.own.source",n.source,I.source.pin);eq("closure.own.status",n.status,"SOURCE_ONLY_UNCOMPILED");continue;}
  const p=Q.provider_rows.find(x=>x.module===n.module);yes("qualified."+i+".row",p);if(p){eq("qualified."+i+".source",p.row.source,n.source);eq("qualified."+i+".object",p.row.object,n.qualification.object);eq("qualified."+i+".index",p.index,n.qualification.provider_index);eq("qualified."+i+".module",p.row.module,n.module);}
  for(const imp of n.imports.filter(x=>x.startsWith("P196.")))yes("topology."+n.module+"."+imp,L.topological_order.indexOf(imp)<L.topological_order.indexOf(n.module));
 }
 eq("authority.closure",L.current_authority,Q.authority);eq("authority.contracts",C.current_authority,Q.authority);eq("qualified.count",Q.qualified.length,6);
 const E=JSON.parse(I.exclusions.raw);yes("fresh.source",!E.excluded_source_ids.includes(I.source.pin.git_blob));yes("fresh.driver",!E.excluded_source_ids.includes(I.driver.pin.git_blob));eq("current.identity",I.exclusions.pin,Q.authority.current);
 const old=H.contractDeclarations(I.prefix_source.raw);eq("retained_prefix.count",old.length,12);for(let i=0;i<12;i++){eq("retained_prefix."+i+".name",old[i].name,parsed[i].name);eq("retained_prefix."+i+".body",old[i].full_declaration,parsed[i].full_declaration);}
 for(const key of["additive_inverse","width_inverse"]){const V=JSON.parse(I[key].raw);eq(key+".before",H.textPin(V.before.raw),V.before.pin);eq(key+".after",H.textPin(V.after.raw),V.after.pin);}
 eq("additive_chain.after",JSON.parse(I.additive_inverse.raw).after.pin,JSON.parse(I.width_inverse.raw).before.pin);eq("width_chain.current",JSON.parse(I.width_inverse.raw).after.pin,I.source.pin);
 yes("source.no_admission",!/\b(?:sorry|admit|native_decide)\b/.test(H.maskLean(S)));yes("source.no_axiom_declaration",!/^\s*axiom\s/m.test(H.maskLean(S)));
 yes("exact_seam_type",T.types.find(x=>x.name==="scalar_legal_saturated_alternates").complete_imported_type.includes("g i + g ((i + 1) % p) = 1"));
 yes("same_growth_definition",T.types.find(x=>x.name==="scalar_legal_saturated_alternates").complete_imported_type.includes("p = 2 * (grownMiddle g 3 p - 3)"));
 yes("same_actual_overflow",T.types.find(x=>x.name==="scalar_legal_prefix_overflow").complete_imported_type.includes("∀ t, overflowAt q W t = g t"));
 return{schema:"P196_SATURATED_ALTERNATION_STATIC_CHECKS_V1",status:findings.length?"FINDINGS":"PASS",comparisons:checks.length,findings,checks,source_compiler_invocations:0,imported_driver_invocations:0,graph_searches:0};
}