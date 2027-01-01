return function(I,H){
 const rows=[];const check=(name,ok)=>rows.push({name,pass:!!ok});const eq=H.equal;
 const pin=(raw,p,name)=>check(name,eq(H.textPin(raw),p));
 const A=I.API,P=I.priorAPI,D=I.declarations,T=I.types,C=I.contracts,S=I.SDK,L=I.closure,Q=I.qualification,R=I.reuse;
 pin(I.source,A.subject.source,"current source bytes");
 pin(I.driver,A.subject.driver,"unchanged complete driver bytes");
 check("literal complete API source",A.subject.full_source_utf8===I.source);
 check("literal complete API driver",A.subject.full_driver_utf8===I.driver);
 for(const [k,p] of Object.entries(I.documentPins))pin(I.raws[k],p,"document "+k);
 check("three public types",T.types.length===3&&A.public_types.length===3);
 check("27 declarations",D.declarations.length===27);
 check("complete source projection",D.full_source_utf8===I.source);
 check("complete driver projection",T.full_driver_utf8===I.driver);
 check("current public types projection",eq(A.public_types,T.types));
 const oldDs=H.contractDeclarations(P.subject.full_source_utf8);
 for(const d of D.declarations){
  const name=d.qualified_name;
  check(name+" current owner",eq(d.source,A.subject.source));
  check(name+" whole extent",I.source.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  check(name+" byte extent",H.textPin(I.source.slice(0,d.source_start_utf16)).bytes===d.source_start_byte&&H.textPin(I.source.slice(0,d.source_end_utf16)).bytes===d.source_end_byte);
  pin(d.full_header,d.header_identity,name+" complete header hash");
  pin(d.full_declaration,d.declaration_identity,name+" complete body hash");
  const old=oldDs.find(x=>x.name===d.name);
  check(name+" unchanged header",!!old&&old.full_header===d.full_header);
  if(!["nine_defect_formula","nine_preserving_port_defect_sign"].includes(d.name))check(name+" unchanged body",!!old&&old.full_declaration===d.full_declaration);
 }
 for(const t of T.types){
  const d=D.declarations.find(x=>x.name===t.name);
  check(t.name+" whole public header",!!d&&!d.private&&d.full_header===t.complete_source_type);
  check(t.name+" complete type derivation",H.typeFromHeader(t.complete_source_type)===t.complete_imported_type);
  check(t.name+" complete example extent",I.driver.slice(t.driver_start_utf16,t.driver_end_utf16)===t.complete_imported_example);
  check(t.name+" whole public declaration extent",!!d&&I.source.slice(t.source_start_utf16,t.source_end_utf16)===d.full_declaration&&d.full_declaration.startsWith(t.complete_source_type));
  pin(t.complete_imported_type,t.type_identity,t.name+" imported type hash");
  pin(t.complete_imported_example,t.example_identity,t.name+" complete example hash");
 }
 const audits=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 check("exact ordered source audits",eq(audits(I.source),A.ordered_axiom_audits));
 check("exact ordered driver audits",eq(audits(I.driver),A.ordered_axiom_audits));
 check("ordered audits literal",eq(A.ordered_axiom_audits,P.ordered_axiom_audits));
 const owners=(packet)=>new Map(packet.whole_sources.map(x=>[x.source.git_blob,x]));
 for(const [label,packet,prior] of [["project",C,I.priorContracts],["SDK",S,I.priorSDK]]){
  const om=owners(packet);
  for(const o of packet.whole_sources)pin(o.full_source_utf8,o.source,label+" whole owner "+o.module);
  for(const c of packet.contracts){
   const o=om.get(c.source.git_blob);check(label+" "+c.qualified_name+" full owner",!!o);
   if(!o)continue;
   check(label+" "+c.qualified_name+" whole declaration",o.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
   check(label+" "+c.qualified_name+" full header",c.full_declaration.startsWith(c.full_header));
   check(label+" "+c.qualified_name+" byte extent",H.textPin(o.full_source_utf8.slice(0,c.source_start_utf16)).bytes===c.source_start_byte&&H.textPin(o.full_source_utf8.slice(0,c.source_end_utf16)).bytes===c.source_end_byte);
   pin(c.full_header,c.header_identity,label+" "+c.qualified_name+" header hash");
   pin(c.full_declaration,c.declaration_identity,label+" "+c.qualified_name+" declaration hash");
   const old=prior.contracts.find(x=>x.qualified_name===c.qualified_name);
   if(old)check(label+" "+c.qualified_name+" retained contract",old.full_header===c.full_header&&old.full_declaration===c.full_declaration&&eq(old.source,c.source));
   else check("sole added SDK cast contract",label==="SDK"&&c.qualified_name==="Int.ofNat_eq_coe");
  }
 }
 check("29 project contracts retained",C.contracts.length===29&&I.priorContracts.contracts.length===29);
 check("53 prior plus sole added SDK contract",S.contracts.length===54&&I.priorSDK.contracts.length===53);
 const modules=new Set(L.nodes.map(n=>n.module)),order=new Map(L.topological_order.map((x,i)=>[x,i]));
 check("40 complete modules",L.nodes.length===40&&modules.size===40);
 for(const n of L.nodes){
  pin(n.full_source_utf8,n.source,"closure source "+n.module);
  const im=[...H.maskLean(n.full_source_utf8).matchAll(/^import\s+([^\r\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  check("literal imports "+n.module,eq(im,n.imports));
  for(const x of im)check("closed direct edge "+n.module+" -> "+x,(modules.has(x)?L.edges:L.standard_edges).some(e=>e.from===n.module&&e.to===x));
  if(n.status==="QUALIFIED_CURRENT164"){
   const p=I.providers.providers.find(x=>x.module===n.module);
   check("whole original provider "+n.module,!!p&&eq(p,n.qualification.complete_original_scope));
   check("exact qualified source/object "+n.module,!!p&&eq(p.source,n.source)&&eq(p.object,n.object));
   check("provider authority "+n.module,eq(n.qualification.authority,A.current_authority.providers));
  }else if(n.module===A.subject.module){
   check("own remains source only",n.status==="OWN_SOURCE_ONLY_UNCOMPILED_MEASURED_NATIVE26_SUCCESSOR"&&eq(n.source,A.subject.source)&&n.object===null);
  }else{
   check("sole pending parent",n.module==="P196.OriginalMotifNineRightDefect"&&n.source.git_blob==="d3261c226a98fb0c1a1a4e09a1bc4924023759e8"&&n.object===null);
   check("pending parent closed peer retained",n.qualification.source_peer.git_blob==="fcdd98d81b9c653ccd8d57caf4f6e1156fa5cc8d");
  }
 }
 for(const e of L.edges)check("topological "+e.from+" -> "+e.to,order.get(e.to)<order.get(e.from));
 check("38 qualified + 1 pending + own",L.nodes.filter(n=>n.status==="QUALIFIED_CURRENT164").length===38&&Q.qualified_parent_rows.length===38&&Q.pending_parent_rows.length===1);
 for(const q of Q.qualified_parent_rows){
  const p=I.providers.providers.find(x=>x.module===q.module);
  check("qualification whole row "+q.module,!!p&&eq(p,q.complete_original_scope)&&eq(p.source,q.source)&&eq(p.object,q.object));
 }
 const donors=owners(R);
 for(const r of R.records){
  const o=donors.get(r.donor_source.git_blob);
  check("literal donor owner "+r.name,!!o&&eq(H.textPin(o.full_source_utf8),r.donor_source));
  check("literal donor extent "+r.name,!!o&&o.full_source_utf8.slice(r.donor_extent.source_start_utf16,r.donor_extent.source_end_utf16)===r.donor_extent.full_declaration);
  check("literal current reuse extent "+r.name,I.source.slice(r.current_extent.source_start_utf16,r.current_extent.source_end_utf16)===r.current_extent.full_declaration);
  check("whole reused body "+r.name,r.whole_declaration_literal&&r.current_extent.full_declaration===r.donor_extent.full_declaration&&!r.imported_private_name);
 }
 check("14 donor declarations",R.records.length===14);
 for(const f of I.files)pin(I.deliveryBlobs[f.git_blob],{git_blob:f.git_blob,bytes:f.bytes,sha256:f.sha256},"delivery "+f.path);
 for(const d of I.inverseIndex.documents){
  const x=JSON.parse(I.deliveryBlobs[d.inverse.git_blob]);
  pin(x.full_before_utf8,d.before,"metadata before "+d.document);
  pin(x.full_after_utf8,d.after,"metadata after "+d.document);
  check("whole metadata forward "+d.document,eq(x.before,d.before)&&eq(x.after,d.after));
 }
 check("11 complete metadata inverses",I.inverseIndex.documents.length===11);
 check("101-check core retained",I.core.comparisons===101&&I.core.findings.length===0&&eq(I.core.subject.source,A.subject.source)&&eq(I.core.subject.driver,A.subject.driver));
 check("native actions remain zero",A.native_invocations===0&&A.source_compiler_invocations===0&&A.imported_driver_invocations===0&&A.ref_mutations===0);
 return {schema:"P196_NINE_RETURN_SIGNS_NATIVE26_FINAL_PEER_CHECKS_V1",checks:rows,comparisons:rows.length,findings:rows.filter(x=>!x.pass),execution:{native:0,compiler:0,ref_mutations:0}};
};