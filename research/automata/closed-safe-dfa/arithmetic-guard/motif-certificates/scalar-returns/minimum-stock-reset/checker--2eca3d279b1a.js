function checkMinimumStock(I,H) {
  const rows=[], findings=[];
  const eq=(name,a,b)=>{const ok=H.equal(a,b);rows.push({name,ok});if(!ok)findings.push({name,expected:b,actual:a});};
  const yes=(name,a)=>eq(name,!!a,true);
  const pin=(name,raw,p)=>{const q=H.textPin(raw);eq(name+".git_blob",q.git_blob,p.git_blob);eq(name+".bytes",q.bytes,p.bytes);eq(name+".sha256",q.sha256,p.sha256);};
  const norm=s=>s.replace(/\s+/g," ").trim();
  const module="P196.OriginalMotifScalarMinimumStockReset";
  const S=I.source,D=I.driver,ds=H.contractDeclarations(S),pub=ds.filter(d=>!d.private);
  pin("subject.source",S,I.subject.source);pin("subject.driver",D,I.subject.driver);
  eq("subject.module",I.subject.module,module);
  eq("declaration_count",ds.length,36);eq("public_count",pub.length,1);
  eq("private_count",ds.filter(d=>d.private).length,35);
  yes("source has no placeholder or evaluator token",!/\b(sorry|admit|native_decide|run_tac|unsafe|partial)\b/.test(S));
  yes("driver has no placeholder or evaluator token",!/\b(sorry|admit|native_decide|run_tac|unsafe|partial)\b/.test(D));
  yes("source has no axiom declaration",!/^axiom\b/m.test(H.maskLean(S)));
  eq("driver imports only subject",[...H.maskLean(D).matchAll(/^import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]),[module]);
  const audits=raw=>[...raw.matchAll(/^#print axioms\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);
  eq("source ordered audits",audits(S),I.types.ordered_axiom_audits);eq("driver ordered audits",audits(D),audits(S));
  eq("one audit",audits(S).length,1);
  eq("declarations subject source",I.declarations.subject.source,I.subject.source);
  eq("declarations full source",I.declarations.full_source_utf8,S);
  for(let i=0;i<ds.length;i++){
    const d=ds[i],r=I.declarations.declarations[i];
    eq("decl."+i+".name",r.name,d.name);eq("decl."+i+".private",r.private,d.private);
    eq("decl."+i+".header",r.full_header,d.full_header);eq("decl."+i+".body",r.full_declaration,d.full_declaration);
    eq("decl."+i+".source",r.source,I.subject.source);
    eq("decl."+i+".extent",[r.source_start_utf16,r.source_end_utf16],[d.source_start_utf16,d.source_end_utf16]);
    eq("decl."+i+".byte_extent",[r.source_start_byte,r.source_end_byte],[H.textPin(S.slice(0,d.source_start_utf16)).bytes,H.textPin(S.slice(0,d.source_end_utf16)).bytes]);
    pin("decl."+i+".header_identity",r.full_header,r.header_identity);pin("decl."+i+".declaration_identity",r.full_declaration,r.declaration_identity);
  }
  eq("type count",I.types.types.length,1);eq("type doc source",I.types.subject.source,I.subject.source);
  eq("type doc driver",I.types.subject.driver,I.subject.driver);eq("type doc driver text",I.types.full_driver_utf8,D);
  const t=I.types.types[0];
  eq("public header",t.complete_source_type,pub[0].full_header);eq("imported full type",norm(t.complete_imported_type),norm(H.typeFromHeader(pub[0].full_header)));
  eq("driver exact complete example",D.slice(t.driver_start_utf16,t.driver_end_utf16),t.complete_imported_example);
  yes("driver RHS is complete qualified theorem",t.complete_imported_example.endsWith("@"+module+"."+pub[0].name));
  eq("source header exact extent",S.slice(t.source_start_utf16,t.source_end_utf16),t.complete_source_type);
  pin("type identity",t.complete_imported_type,t.type_identity);pin("example identity",t.complete_imported_example,t.example_identity);
  eq("whole addition source",I.addition.after.full_source_utf8,S);eq("whole addition driver",I.addition.after.full_driver_utf8,D);
  eq("whole addition pins",[I.addition.after.source,I.addition.after.driver],[I.subject.source,I.subject.driver]);
  const inv=I.inverse;
  pin("inverse.before",inv.before.full_source_utf8,inv.before.source);pin("inverse.after",inv.after.full_source_utf8,inv.after.source);
  eq("inverse current source",inv.after.full_source_utf8,S);eq("inverse regions",inv.regions.length,1);
  let fw=inv.before.full_source_utf8,bw=S;
  for(const r of [...inv.regions].sort((a,b)=>b.before_start_utf16-a.before_start_utf16)){
    eq("inverse region old",fw.slice(r.before_start_utf16,r.before_end_utf16),r.before_text);
    fw=fw.slice(0,r.before_start_utf16)+r.after_text+fw.slice(r.before_end_utf16);
  }
  for(const r of [...inv.regions].sort((a,b)=>b.after_start_utf16-a.after_start_utf16)){
    eq("inverse region new",bw.slice(r.after_start_utf16,r.after_end_utf16),r.after_text);
    bw=bw.slice(0,r.after_start_utf16)+r.before_text+bw.slice(r.after_end_utf16);
  }
  eq("inverse forward",fw,S);eq("inverse reverse",bw,inv.before.full_source_utf8);
  const beforeDS=H.contractDeclarations(inv.before.full_source_utf8);
  eq("prior declarations retained",beforeDS.length,35);
  for(const d of beforeDS)eq("prior literal."+d.name,ds.find(r=>r.name===d.name).full_declaration,d.full_declaration);
  const nodes=I.closure.nodes,nmap=new Map(nodes.map(n=>[n.module,n]));
  eq("closure root",I.closure.root,module);eq("closure nodes",nodes.length,43);
  eq("closure pending imports",I.closure.counts.pending_parents,0);eq("closure qualified imports",I.closure.counts.qualified_providers,42);
  eq("provider count",I.providers.providers.length,192);
  for(const [key,raw] of Object.entries(I.authority_raw))pin("authority."+key,raw,I.authority[key]);
  eq("closure authority",I.closure.current_authority,I.authority);
  for(const n of nodes){
    pin("closure."+n.module+".source",n.full_source_utf8,n.source);
    const imports=[...H.maskLean(n.full_source_utf8).matchAll(/^import\s+([^\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));
    eq("closure."+n.module+".imports",n.imports,imports);
    if(n.module===module){eq("own source status",n.status,"SOURCE_ONLY_UNCOMPILED");eq("own object",n.object,null);eq("own source exact",n.source,I.subject.source);continue;}
    const idx=I.providers.providers.findIndex(p=>p.module===n.module),p=I.providers.providers[idx];
    yes("provider exists."+n.module,idx>=0);
    eq("provider source."+n.module,n.source,p.source);eq("provider object."+n.module,n.object,p.object);
    eq("provider qualified."+n.module,n.qualification.status,"QUALIFIED_ACTUAL192");
    eq("provider path."+n.module,n.qualification.path,"providers["+idx+"]");eq("provider authority."+n.module,n.qualification.authority,I.authority.providers);
    for(const m of imports.filter(m=>m!=="Std"&&m!=="Lean.Elab.Tactic.Omega"))yes("topological."+n.module+"."+m,nmap.has(m)&&nmap.get(m).index<n.index);
  }
  const actualEdges=nodes.flatMap(n=>n.imports.filter(m=>m!=="Std"&&m!=="Lean.Elab.Tactic.Omega").map(to=>({from:n.module,to})));
  eq("complete project edges",I.closure.edges,actualEdges);
  eq("complete standard edges",I.closure.standard_edges,nodes.flatMap(n=>n.imports.filter(m=>m==="Std"||m==="Lean.Elab.Tactic.Omega").map(to=>({from:n.module,to}))));
  eq("topological order",I.closure.topological_order,nodes.map(n=>n.module));
  function contracts(label,doc,official){
    const owners=new Map(doc.whole_sources.map(w=>[w.module,w]));
    for(const w of doc.whole_sources){
      pin(label+".owner."+w.module,w.full_source_utf8,w.source);
      if(!official)eq(label+".owner admitted."+w.module,w.source,nmap.get(w.module).source);
      else yes(label+".official release."+w.module,typeof w.official_url==="string"&&w.official_url.includes("/v4.19.0/"));
    }
    for(const r of doc.contracts){
      const w=owners.get(r.module);yes(label+".owner present."+r.index,!!w);
      eq(label+".source."+r.index,r.source,w.source);
      eq(label+".extent."+r.index,w.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);
      yes(label+".full header."+r.index,r.full_declaration.startsWith(r.full_header)&&r.full_header.length>10&&/\b(theorem|def|abbrev|structure|inductive|axiom)\b/.test(r.full_header));
      eq(label+".byte extent."+r.index,[r.source_start_byte,r.source_end_byte],[H.textPin(w.full_source_utf8.slice(0,r.source_start_utf16)).bytes,H.textPin(w.full_source_utf8.slice(0,r.source_end_utf16)).bytes]);
      pin(label+".header."+r.index,r.full_header,r.header_identity);pin(label+".declaration."+r.index,r.full_declaration,r.declaration_identity);
      if(!official){yes(label+".public."+r.index,!r.private);eq(label+".qualification."+r.index,r.current_qualification,nmap.get(r.module).qualification);}
    }
  }
  contracts("project",I.contracts,false);contracts("SDK",I.sdk,true);
  eq("project contract count",I.contracts.contracts.length,25);eq("SDK contract count",I.sdk.contracts.length,42);
  for(const g of I.sdk.generated_declaration_bindings)eq("generated owner."+g.name,I.sdk.contracts[g.contract_index].qualified_name,g.owner);
  for(const w of I.sdk.default_import_route.whole_route_sources)pin("SDK route."+w.module,w.full_source_utf8,w.source);
  const sdkb=I.sdk.inherited_Omega_SDK.full_boundary;
  pin("official Omega source",sdkb.full_source_utf8,sdkb.source);pin("official Omega frontend",sdkb.frontend.full_source_utf8,sdkb.frontend.source);
  eq("official Omega module",sdkb.module,"Lean.Elab.Tactic.Omega");eq("official release",I.sdk.release,"Lean v4.19.0");
  eq("literal donor count",I.reuse.rows.length,24);
  const donorMap=new Map(I.reuse.whole_donors.map(d=>[d.module,d]));
  for(const d of I.reuse.whole_donors){pin("donor."+d.module,d.full_source_utf8,d.source);eq("donor admitted."+d.module,d.source,nmap.get(d.module).source);}
  for(const r of I.reuse.rows){
    const d=donorMap.get(r.donor.module),own=ds.find(x=>x.name===r.name);
    eq("reuse."+r.name+".whole declaration",r.donor.full_declaration,r.consumer.full_declaration);
    eq("reuse."+r.name+".local declaration",own.full_declaration,r.consumer.full_declaration);
    eq("reuse."+r.name+".donor extent",d.full_source_utf8.slice(r.donor.source_start_utf16,r.donor.source_end_utf16),r.donor.full_declaration);
    eq("reuse."+r.name+".consumer extent",S.slice(r.consumer.source_start_utf16,r.consumer.source_end_utf16),r.consumer.full_declaration);
    yes("reuse."+r.name+".private local",r.donor.private&&r.consumer.private&&own.private);
    eq("reuse."+r.name+".source",r.consumer.source,I.subject.source);
    eq("reuse."+r.name+".qualified donor",r.donor.qualification,nmap.get(r.donor.module).qualification);
    pin("reuse."+r.name+".declaration",r.consumer.full_declaration,r.declaration_identity);
  }
  eq("local scalarAlias count",ds.filter(d=>d.name==="scalarAlias").length,1);
  const mask=H.maskLean(S),localNames=new Set(ds.map(d=>d.name));
  for(const donor of I.reuse.whole_donors)for(const d of H.contractDeclarations(donor.full_source_utf8).filter(d=>d.private)){
    const re=new RegExp("\\b"+d.name.split(".").join("\\.")+"\\b");
    if(re.test(mask))yes("private donor name has local binding."+donor.module+"."+d.name,localNames.has(d.name));
  }
  eq("packet current source",I.packet.subject.source,I.subject.source);eq("packet current source text",I.packet.subject.full_source_utf8,S);
  eq("packet count",I.packet.counts,{declarations:36,private_declarations:35,public_types:1,ordered_audits:1,literal_private_adapters:24});
  return {schema:"static-exact-source-and-contract-checks-v1",status:findings.length?"STATIC_FINDINGS":"STATIC_CHECKS_CLOSED_NATIVE_PENDING",subject:I.subject,comparisons:rows.length,findings,checks:rows,execution:{source_compiler_invocations:0,imported_driver_invocations:0,native_invocations:0,grid_evaluations:0,original_endpoint_requests:0,ref_mutations:0}};
}
