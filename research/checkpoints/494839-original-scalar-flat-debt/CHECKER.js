return function(I,H){
 const rows=[];const ck=(name,ok)=>rows.push({name,pass:!!ok});const eq=H.equal;
 const pin=(raw,p,label)=>ck(label,eq(H.textPin(raw),p));
 const {source,driver,D,T,C,S,L,Q,R,A,providers}=I;
 pin(source,I.sourcePin,"whole source");pin(driver,I.driverPin,"whole driver");
 ck("source absent from qualified pool",!providers.providers.some(p=>p.source.git_blob===I.sourcePin.git_blob));
 ck("whole source declared",D.full_source_utf8===source&&eq(D.source,I.sourcePin));
 ck("whole driver declared",T.full_driver_utf8===driver&&eq(T.driver,I.driverPin));
 const parsed=H.contractDeclarations(source);
 ck("complete declaration count",parsed.length===D.declarations.length&&D.declarations.length===I.expected.declarations);
 for(const d of D.declarations){
  const raw=source.slice(d.source_start_utf16,d.source_end_utf16),p=parsed.find(p=>p.name===d.name);
  ck("whole body "+d.name,raw===d.full_declaration&&!!p&&p.full_declaration===raw);
  ck("current owner "+d.name,eq(d.source,I.sourcePin));
  ck("byte offsets "+d.name,H.textPin(source.slice(0,d.source_start_utf16)).bytes===d.source_start_byte&&H.textPin(source.slice(0,d.source_end_utf16)).bytes===d.source_end_byte);
  const expectedHeader=!d.private&&d.full_declaration.includes("\n    let ")?d.full_declaration.slice(0,d.full_declaration.indexOf(" := by\n")):p?.full_header;
  ck("complete header "+d.name,d.full_header===expectedHeader);
  pin(d.full_header,d.header_identity,"header hash "+d.name);pin(d.full_declaration,d.declaration_identity,"body hash "+d.name);
 }
 ck("complete public count",T.types.length===I.expected.types&&D.declarations.filter(d=>!d.private).length===T.types.length);
 for(const t of T.types){
  const d=D.declarations.find(d=>d.name===t.name);
  ck("full public header "+t.name,!!d&&!d.private&&t.complete_source_type===d.full_header);
  ck("full imported type "+t.name,H.typeFromHeader(t.complete_source_type)===t.complete_imported_type);
  ck("full imported example "+t.name,driver.slice(t.driver_start_utf16,t.driver_end_utf16)===t.complete_imported_example&&t.complete_imported_example==="example : "+t.complete_imported_type+" :=\n  @"+t.qualified_name);
  pin(t.complete_imported_type,t.type_identity,"type hash "+t.name);pin(t.complete_imported_example,t.example_identity,"example hash "+t.name);
 }
 const audits=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 ck("ordered source audits",eq(audits(source),T.ordered_axiom_audits));
 ck("ordered driver audits",eq(audits(driver),T.ordered_axiom_audits));
 ck("type/audit count",T.ordered_axiom_audits.length===I.expected.audits);
 for(const [label,packet]of [["project",C],["SDK",S]]){
  const owners=new Map(packet.whole_sources.map(o=>[o.source.git_blob,o]));
  for(const o of packet.whole_sources)pin(o.full_source_utf8,o.source,label+" whole supplier "+o.module);
  for(const c of packet.contracts){
   const o=owners.get(c.source.git_blob),name=c.qualified_name??"anonymous instance "+c.index;
   ck(label+" exact extent "+name,!!o&&o.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
   ck(label+" complete header "+name,c.full_declaration.startsWith(c.full_header));
   ck(label+" byte extent "+name,!!o&&H.textPin(o.full_source_utf8.slice(0,c.source_start_utf16)).bytes===c.source_start_byte&&H.textPin(o.full_source_utf8.slice(0,c.source_end_utf16)).bytes===c.source_end_byte);
   pin(c.full_header,c.header_identity,label+" header hash "+name);pin(c.full_declaration,c.declaration_identity,label+" body hash "+name);
   if(label==="project"){
    const n=L.nodes.find(n=>n.module===c.module);
    ck("qualified contract owner "+name,!!n&&eq(n.source,c.source)&&eq(n.qualification,c.current_qualification));
    if(c.qualified_name===null)ck("anonymous instance has no invented name",c.name===null&&c.kind==="instance"&&c.full_header.startsWith("instance "));
   }else ck("official exact SDK release "+name,/lean4\/(?:blob\/)?v4\.19\.0\//.test(c.official_url));
  }
 }
 ck("project contract count",C.contracts.length===I.expected.contracts);
 ck("SDK contract count",S.contracts.length===I.expected.SDK);
 if(S.default_import_route){
  const route=S.default_import_route;
  for(const o of route.whole_route_sources)pin(o.full_source_utf8,o.source,"whole default SDK route "+o.module);
  for(let i=0;i<route.modules.length-1;i++)ck("default SDK edge "+route.modules[i]+" -> "+route.modules[i+1],route.whole_route_sources[i].full_source_utf8.split("\n").includes("import "+route.modules[i+1]));
 }
 const modules=new Set(L.nodes.map(n=>n.module)),order=new Map(L.topological_order.map((m,i)=>[m,i]));
 ck("whole module graph count",modules.size===L.nodes.length&&L.nodes.length===I.expected.qualified+I.expected.pending+1);
 for(const n of L.nodes){
  pin(n.full_source_utf8,n.source,"whole source graph "+n.module);
  const imports=[...H.maskLean(n.full_source_utf8).matchAll(/^import\s+([^\r\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  ck("exact direct imports "+n.module,eq(imports,n.imports));
  for(const m of imports)ck("complete direct edge "+n.module+" -> "+m,(modules.has(m)?L.edges:L.standard_edges).some(e=>e.from===n.module&&e.to===m));
  if(n.module===L.root)ck("own source remains pending",n.status==="OWN_SOURCE_ONLY_UNCOMPILED"&&n.object===null&&eq(n.source,I.sourcePin));
  else if(n.status==="PEER_CLOSED_SOURCE_ONLY_PARENT"){
   const p=I.pending_parents.find(p=>p.module===n.module);
   ck("pending parent exact source "+n.module,!!p&&eq(n.source,p.source)&&n.object===null);
   ck("pending parent exact API "+n.module,!!p&&eq(n.API,p.API)&&eq(n.source_peer,p.peer));
   ck("pending parent closed subject "+n.module,!!p&&eq(p.peerBody.subject.source,n.source)&&eq(p.peerBody.subject.API,n.API)&&p.peerBody.findings.length===0);
  }else{
   const p=providers.providers.find(p=>p.module===n.module);
   ck("exact qualified source/object "+n.module,!!p&&eq(n.source,p.source)&&eq(n.object,p.object));
   ck("whole original qualification "+n.module,!!p&&eq(n.qualification.complete_original_scope,p)&&eq(n.qualification.authority,L.current_authority.providers));
  }
 }
 for(const e of L.edges)ck("topological edge "+e.from+" -> "+e.to,order.get(e.to)<order.get(e.from));
 ck("exact qualified and pending parent partition",L.counts.pending_parents===I.expected.pending&&Q.pending_parent_rows.length===I.expected.pending&&Q.qualified_parent_rows.length===I.expected.qualified);
 for(const q of Q.qualified_parent_rows){
  const p=providers.providers.find(p=>p.module===q.module);
  ck("qualified whole row "+q.module,!!p&&eq(q.complete_original_scope,p)&&eq(q.source,p.source)&&eq(q.object,p.object));
 }
 const owners=new Map(R.whole_sources.map(o=>[o.source.git_blob,o]));
 for(const o of R.whole_sources)pin(o.full_source_utf8,o.source,"whole reuse donor "+o.module);
 for(const r of R.records){
  const o=owners.get(r.donor_source.git_blob);
  ck("literal donor extent "+r.name,!!o&&o.full_source_utf8.slice(r.donor_extent.source_start_utf16,r.donor_extent.source_end_utf16)===r.donor_extent.full_declaration);
  ck("literal current adapter "+r.name,source.slice(r.current_extent.source_start_utf16,r.current_extent.source_end_utf16)===r.current_extent.full_declaration&&r.current_extent.full_declaration===r.donor_extent.full_declaration);
  ck("no imported private name "+r.name,r.whole_declaration_literal&&!r.imported_private_name);
 }
 ck("whole addition source",A.after.full_source_utf8===source&&eq(A.after.source,I.sourcePin));
 ck("whole addition driver",A.after.full_driver_utf8===driver&&eq(A.after.driver,I.driverPin));
 ck("empty prior artifact",A.before.source===null&&A.before.driver===null&&A.before.full_source_utf8===""&&A.before.full_driver_utf8==="");
 ck("no forbidden source placeholders",!/(?:\bsorry\b|\badmit\b|\baxiom\s+[A-Za-z_]|native_decide|run_tac)/.test(H.maskLean(source)));
 for(const [name,p]of Object.entries(I.pins))pin(I.raws[name],p,"packet pin "+name);
 if(I.inverse){
  const v=I.inverse;
  pin(v.before.full_source_utf8,v.before.source,"complete preliminary source history");
  pin(v.after.full_source_utf8,v.after.source,"complete current source history");
  pin(v.before.full_driver_utf8,v.before.driver,"complete preliminary driver history");
  pin(v.after.full_driver_utf8,v.after.driver,"complete current driver history");
  let f=v.before.full_source_utf8,b=v.after.full_source_utf8;
  for(const r of v.proof_regions){ck("unique source inverse forward "+r.index,f.split(r.before).length===2);f=f.replace(r.before,r.after);}
  for(const r of [...v.proof_regions].reverse()){ck("unique source inverse backward "+r.index,b.split(r.after).length===2);b=b.replace(r.after,r.before);}
  ck("whole source inverse forward",f===source);ck("whole source inverse backward",b===v.before.full_source_utf8);
  ck("current inverse driver",v.after.full_driver_utf8===driver);
 }
 return {schema:"P196_SCALAR_FLAT_DEBT_COMPLETE_STATIC_CHECKS_V1",subject:{source:I.sourcePin,driver:I.driverPin},comparisons:rows.length,checks:rows,findings:rows.filter(r=>!r.pass),execution:{source:0,driver:0,native:0,grids:0,refs:0}};
};