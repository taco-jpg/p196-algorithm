function checkCurrentPacket(data,H){
 const checks=[]; const eq=(label,a,b)=>checks.push({label,ok:H.equal(a,b)});
 const yes=(label,b)=>checks.push({label,ok:!!b});
 const gm=new Map(data.graph.modules.map(x=>[x.module,x]));
 eq("graph_unique",gm.size,data.graph.modules.length);
 const order=data.graph.topological_order;
 for(const r of data.graph.modules)for(const d of r.imports)if(gm.has(d))yes(r.module+":dependency_order:"+d,order.indexOf(d)<order.indexOf(r.module));
 eq("graph_artifacts",data.graph.modules.filter(x=>x.object).length,47);
 let sites=0,privateSites=0,publicSites=0,totalOwn=0,totalTypes=0,totalAudits=0;
 for(const packet of data.packets){
  const a=packet.api,m=a.subject.module,s=a.whole_source_utf8,driver=a.complete_public_type_driver.whole_utf8,prior=packet.priorAPI;
  eq(m+":source_pin",H.textPin(s),a.subject.source);eq(m+":driver_pin",H.textPin(driver),a.subject.driver);
  eq(m+":graph_source",gm.get(m).source,a.subject.source);
  eq(m+":source_only",a.execution.native,false);
  if(prior){eq(m+":driver_unchanged",a.subject.driver,prior.subject.driver);eq(m+":own_count",a.own_declarations.length,prior.own_declarations.length);}
  for(const [i,d] of a.own_declarations.entries()){
   eq(m+":"+d.name+":span",s.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);
   yes(m+":"+d.name+":header_prefix",d.full_declaration.startsWith(d.full_header));
   eq(m+":"+d.name+":declaration_hash",H.textPin(d.full_declaration),d.declaration_identity);
   if(prior)eq(m+":"+d.name+":header_unchanged",d.full_header,prior.own_declarations[i].full_header);
  }
  for(const p of a.public_types){
   const d=a.own_declarations[p.api_declaration_locator[1]];
   eq(m+":"+p.name+":type_header",p.full_header,d.full_header);eq(m+":"+p.name+":type_owner",p.source,a.subject.source);
   eq(m+":"+p.name+":example",driver.slice(p.driver_start_utf16,p.driver_end_utf16),p.full_imported_example);
   eq(m+":"+p.name+":example_hash",H.textPin(p.full_imported_example),p.example_identity);
   eq(m+":"+p.name+":header_hash",H.textPin(p.full_header),p.header_identity);
  }
  const sa=[...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1].trim()),da=[...driver.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1].trim());
  eq(m+":source_audits",sa,a.ordered_audits.map(x=>x.source_label));eq(m+":driver_audits",da,a.ordered_audits.map(x=>x.driver_label));
  for(const c of a.direct_defining_contracts.contracts){
   eq(m+":"+c.module+"."+c.name+":owner",c.source,gm.get(c.module).source);
   eq(m+":"+c.module+"."+c.name+":header_hash",H.textPin(c.full_header),c.header_identity);
   eq(m+":"+c.module+"."+c.name+":body_hash",H.textPin(c.full_declaration),c.declaration_identity);
   const source=data.currentSupplierSources[c.module];if(source)eq(m+":"+c.module+"."+c.name+":current_span",source.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);
  }
  for(const c of a.literal_private_adapter_copies){
   const parent=data.packets.find(p=>p.api.subject.module===c.current_parent_module).api;
   const pd=parent.own_declarations[c.current_parent_declaration_locator[1]];
   eq(m+":"+c.name+":literal_current_copy",c.full_declaration,pd.full_declaration);
   eq(m+":"+c.name+":local_copy_span",s.slice(...c.current_span),c.full_declaration);
  }
  if(packet.inverse){
   const inv=packet.inverse;let out=inv.before_utf8;
   for(const r of inv.regions){eq(m+":"+r.label+":before_region",out.slice(r.offset_utf16,r.offset_utf16+r.before.length),r.before);out=out.slice(0,r.offset_utf16)+r.after+out.slice(r.offset_utf16+r.before.length);}
   eq(m+":whole_forward",out,inv.after_utf8);eq(m+":inverse_after_is_source",inv.after_utf8,s);
   for(const r of [...inv.regions].reverse()){eq(m+":"+r.label+":after_region",out.slice(r.offset_utf16,r.offset_utf16+r.after.length),r.after);out=out.slice(0,r.offset_utf16)+r.before+out.slice(r.offset_utf16+r.after.length);}
   eq(m+":whole_reverse",out,inv.before_utf8);sites+=inv.regions.length;privateSites+=inv.regions.filter(r=>r.private).length;publicSites+=inv.regions.filter(r=>!r.private).length;
  }
  if(packet.priorPeer){yes(m+":prior_peer_source",JSON.stringify(packet.priorPeer).includes((prior?prior.subject.source:a.subject.source).git_blob));yes(m+":prior_peer_driver",JSON.stringify(packet.priorPeer).includes(a.subject.driver.git_blob));}
  totalOwn+=a.own_declarations.length;totalTypes+=a.public_types.length;totalAudits+=a.ordered_audits.length;
 }
 eq("preventive_sites",sites,19);eq("private_sites",privateSites,18);eq("public_beta_sites",publicSites,1);
 return {schema:"P196_GUARD29_ADAPTER_STATIC_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.ok),counts:{modules:data.packets.length,own_declarations:totalOwn,public_types:totalTypes,ordered_audits:totalAudits,sites,private_sites:privateSites,public_body_sites:publicSites},checks,execution:{Lean:false,native:false,source_or_provider_replay:false,endpoint_or_archive:false}};
}
