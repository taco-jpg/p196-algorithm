function checkCarryCoefficient(D,H){
 const findings=[];let comparisons=0;const ck=(p,l)=>{comparisons++;if(!p)findings.push(l);},eq=H.equal,pin=(r,p,l)=>ck(eq(H.textPin(r),p),l);
 const s=D.source.raw,d=D.driver.raw,decls=D.declarations.declarations;
 pin(s,D.source.pin,"whole source");pin(d,D.driver.pin,"whole imported driver");
 ck(s.startsWith("import P196.OriginalMotifGeometricValue\nimport P196.OriginalMotifCycleBudget\n"),"two exact imports");
 ck(d.startsWith("import P196.OriginalMotifCarryCoefficient\n"),"own imported driver");
 ck(!/\b(sorry|admit|native_decide|run_tac)\b/.test(s),"no proof bypass");
 ck(decls.length===21&&decls.filter(x=>x.private).length===14,"21 declarations / 14 private");
 for(const r of decls){
  ck(eq(r.source,D.source.pin),r.name+" owner");
  ck(s.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration,r.name+" whole declaration");
  pin(r.full_header,r.header_identity,r.name+" header");pin(r.full_declaration,r.declaration_identity,r.name+" declaration");
  ck(r.full_declaration.startsWith(r.full_header),r.name+" literal header");
  ck(H.textPin(s.slice(0,r.source_start_utf16)).bytes===r.source_start_byte,r.name+" UTF8 start");
  ck(H.textPin(s.slice(0,r.source_end_utf16)).bytes===r.source_end_byte,r.name+" UTF8 end");
 }
 const audits=r=>[...r.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
 ck(eq(audits(s),audits(d)),"source and driver ordered audit names");
 ck(eq(audits(s),D.types.ordered_axiom_audits)&&audits(s).length===5,"five complete ordered audits");
 ck(D.types.types.length===7&&D.types.complete_driver_utf8===d,"seven complete imported types");
 let last=-1;
 for(const t of D.types.types){
  const r=decls.find(x=>x.qualified_name===t.qualified_name);
  ck(!!r&&!r.private,t.name+" public");
  ck(t.complete_source_type===r.full_header,t.name+" full source type");
  ck(eq(t.source,D.source.pin)&&t.source_start_utf16===r.source_start_utf16&&t.source_end_utf16===r.source_end_utf16,t.name+" owner extents");
  pin(t.complete_imported_type,t.type_identity,t.name+" full imported type");
  pin(t.complete_imported_example,t.example_identity,t.name+" whole example");
  const at=d.indexOf(t.complete_imported_example);ck(at>last,t.name+" driver placement");last=at;
 }
 ck(D.contracts.contracts.length===37&&D.contracts.whole_suppliers.length===9,"37 project contracts / 9 whole owners");
 for(const w of D.contracts.whole_suppliers)pin(w.full_source_utf8,w.source,w.module+" whole supplier");
 for(const c of D.contracts.contracts){
  const w=D.contracts.whole_suppliers.find(x=>eq(x.source,c.source));
  ck(!!w,c.qualified_name+" supplier present");
  ck(c.private===false&&c.visibility==="public",c.qualified_name+" imported public visibility");
  ck(w.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration,c.qualified_name+" complete source slice");
  ck(c.full_declaration.startsWith(c.full_header),c.qualified_name+" header");
  pin(c.full_header,c.header_identity,c.qualified_name+" header hash");pin(c.full_declaration,c.declaration_identity,c.qualified_name+" declaration hash");
  ck(H.textPin(w.full_source_utf8.slice(0,c.source_start_utf16)).bytes===c.source_start_byte,c.qualified_name+" UTF8 start");
  ck(H.textPin(w.full_source_utf8.slice(0,c.source_end_utf16)).bytes===c.source_end_byte,c.qualified_name+" UTF8 end");
  if(c.qualification.path){const p=D.providers.providers[c.qualification.path[1]];ck(p.module===c.module&&eq(p.source,c.source),c.qualified_name+" actual138 owner");}
  else{ck(c.module==="P196.OriginalMotifGeometricValue"&&eq(c.source,D.geoAPI.subject.source),c.qualified_name+" pending source owner");ck(eq(c.qualification.peer,D.geoPeerPin)&&c.qualification.kind==="CLOSED_SOURCE_PEER_NATIVE_PENDING"&&eq(c.qualification.API,D.geoAPIPin),c.qualified_name+" current measured parent API / closed peer");}
 }
 ck(D.SDK.contracts.length===25&&D.SDK.whole_sources.length===9,"25 SDK contracts / 9 whole official sources");
 for(const w of D.SDK.whole_sources)pin(w.full_source_utf8,w.source,w.module+" complete official source");
 for(const c of D.SDK.contracts){
  const w=D.SDK.whole_sources.find(x=>eq(x.source,c.source));ck(!!w,c.qualified_name+" official owner");
  ck(w.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration,c.qualified_name+" full official slice");
  ck(c.full_declaration.startsWith(c.full_header),c.qualified_name+" attributed header");
  pin(c.full_header,c.header_identity,c.qualified_name+" SDK header");pin(c.full_declaration,c.declaration_identity,c.qualified_name+" SDK declaration");
  ck(c.official_url.includes("/v4.19.0/"),c.qualified_name+" exact official release");
  ck(H.textPin(w.full_source_utf8.slice(0,c.source_start_utf16)).bytes===c.source_start_byte,c.qualified_name+" SDK byte start");
  ck(H.textPin(w.full_source_utf8.slice(0,c.source_end_utf16)).bytes===c.source_end_byte,c.qualified_name+" SDK byte end");
 }
 const nodes=D.closure.nodes;ck(nodes.length===16,"complete sixteen-module closure");
 let qualified=0,pending=0;
 for(const n of nodes){
  const raw=D.closure_sources[n.module];pin(raw,n.source,n.module+" complete closure source");
  const imports=[...raw.matchAll(/^import (.+)$/gm)].flatMap(x=>x[1].split(/\s+/));ck(eq(imports,n.imports),n.module+" literal imports");
  for(const m of imports)ck(m==="Std"||nodes.some(x=>x.index<n.index&&x.module===m),n.module+" topological "+m);
  if(n.object){qualified++;const p=D.providers.providers[n.qualification.path[1]];ck(p.module===n.module&&eq(p.source,n.source)&&eq(p.object,n.object),n.module+" full actual138 object");}
  else if(n.module===D.closure.root){ck(n.status==="OWN_SOURCE_UNCOMPILED",n.module+" own pending");}
  else{pending++;ck(n.module==="P196.OriginalMotifGeometricValue"&&eq(n.API,D.geoAPIPin)&&eq(n.peer,D.geoPeerPin)&&n.status==="CLOSED_SOURCE_AND_IMPORTED_TYPE_PEER_NATIVE_PENDING",n.module+" exact pending parent");}
 }
 ck(qualified===14&&pending===1,"14 qualified / one pending parent / own");
 for(const r of D.reuse.private_visibility_copies){const current=decls.find(x=>x.name===r.name),donor=D.closure_sources["P196.OriginalMotifCertificate"];ck(donor.slice(r.donor_start_utf16,r.donor_end_utf16)===r.complete_literal_declaration,r.name+" literal donor");ck(current.full_declaration===r.complete_literal_declaration,r.name+" literal private adapter");pin(r.complete_literal_declaration,r.identity,r.name+" reuse hash");}
 for(const r of D.addition.files){pin(r.before.full_utf8,r.before.pin,r.kind+" whole addition before");pin(r.after.full_utf8,r.after.pin,r.kind+" whole addition after");ck(r.forward.old_text===r.before.full_utf8&&r.forward.new_text===r.after.full_utf8,r.kind+" forward");ck(r.inverse.old_text===r.after.full_utf8&&r.inverse.new_text===r.before.full_utf8,r.kind+" inverse");}
 ck(D.work.formula.single_geometric_denominator==="T-1","retained one-denominator formula");
 ck(D.work.formula.interface_counterexamples[0].correction==="989901"&&D.work.formula.interface_counterexamples[1].correction==="-8811099","explicit two-witness correction scope");
 for(const c of D.contracts.contracts){const old=D.old_contracts.contracts.find(x=>x.qualified_name===c.qualified_name);ck(c.full_header===old.full_header&&c.full_declaration===old.full_declaration,c.qualified_name+" literal public contract after parent rebind");}
 ck(D.source.raw===D.old_source.raw&&eq(D.source.pin,D.old_source.pin),"whole own source unchanged");
 ck(D.driver.raw===D.old_driver.raw&&eq(D.driver.pin,D.old_driver.pin),"whole own driver unchanged");
 ck(D.parent_binding.current_parent.source.git_blob===D.geoAPI.subject.source.git_blob,"exact repaired parent source");
 ck(D.parent_binding.current_parent.API.git_blob===D.geoAPIPin.git_blob,"exact repaired parent API");
 ck(D.parent_binding.historical_parent.status==="NATIVE15_REJECTED_SOURCE","rejected parent status retained");
 ck(D.geoPeer.status==="COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING","current Root parent peer status");
 ck(eq(D.geoPeer.source,D.geoAPI.subject.source)&&eq(D.geoPeer.driver,D.geoAPI.subject.driver)&&eq(D.geoPeer.API,D.geoAPIPin),"current Root source/driver/API binding");
 ck(D.geoPeer.findings.length===0,"current Root parent peer zero findings");
 ck(eq(D.parent_binding.current_parent.peer,D.geoPeerPin),"parent qualification closes all pending markers");
 return{schema:"P196_CARRY_COEFFICIENT_NATIVE15_PARENT_REBIND_CHECKS_V1",comparisons,findings,passed:findings.length===0,execution:{Lean:0,native:0,source_evaluation:0,grid:0,original_endpoints:0,ref_mutations:0}};
}
