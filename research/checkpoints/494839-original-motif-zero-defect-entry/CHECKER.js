function checkZeroEntry(I,H,T) {
 const checks=[],ck=(name,ok)=>checks.push({name,ok:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pe=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const S=I.source,D=I.driver;
 ck("literal Root source",pe(H.textPin(S),I.source_pin));ck("literal Root driver",pe(H.textPin(D),I.driver_pin));
 ck("forbidden token gate",!/\b(?:sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test((S+"\n"+D).replace(/^#print axioms .*$/gm,"")));
 ck("nine own declarations",I.declarations.declarations.length===9);
 ck("one public declaration",I.declarations.declarations.filter(d=>!d.private).length===1);
 function decl(r,raw,label) {
  ck(label+" exact whole extent",raw.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
  ck(label+" complete header prefix",r.full_declaration.startsWith(r.full_header));
  ck(label+" header hash",pe(H.textPin(r.full_header),r.header_identity));
  ck(label+" declaration hash",pe(H.textPin(r.full_declaration),r.declaration_identity));
  ck(label+" byte extents",H.textPin(raw.slice(0,r.source_start_utf16)).bytes===r.source_start_byte&&H.textPin(raw.slice(0,r.source_end_utf16)).bytes===r.source_end_byte);
 }
 for(const r of I.declarations.declarations){decl(r,S,r.name);ck(r.name+" source pin",pe(r.source,I.source_pin));}
 const row=I.types.types[0],d=I.declarations.declarations.find(d=>d.qualified_name===row.qualified_name);
 ck("one complete imported type",I.types.types.length===1);ck("literal full source header",d.full_header===row.full_source_header);
 ck("complete Pi type",T.typeFromHeader(d.full_header)===row.full_public_type);
 ck("literal whole imported example",D.slice(row.driver_start_utf16,row.driver_end_utf16)===row.full_imported_example);
 const et=row.full_imported_example.slice(row.full_imported_example.indexOf(":")+1,row.full_imported_example.lastIndexOf(":=")).trim();
 ck("complete imported type after indentation",et.replace(/\s+/g," ")===row.full_public_type.replace(/\s+/g," "));
 ck("exact theorem reference",row.full_imported_example.endsWith(row.qualified_name));
 ck("type hash",pe(H.textPin(row.full_public_type),row.type_identity));ck("example hash",pe(H.textPin(row.full_imported_example),row.example_identity));
 const au=s=>[...s.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]);
 ck("source audit",eq(au(S),I.types.ordered_qualified_audits));ck("driver audit",eq(au(D),I.types.ordered_qualified_audits));
 for(const doc of I.addition.documents){ck(doc.name+" before",pe(H.textPin(doc.before.utf8),doc.before.pin));ck(doc.name+" after",pe(H.textPin(doc.after.utf8),doc.after.pin));const f=doc.forward,b=doc.inverse;ck(doc.name+" forward",doc.before.utf8.slice(0,f.at_utf16)+f.insert_utf8+doc.before.utf8.slice(f.at_utf16+f.remove_utf8.length)===doc.after.utf8);ck(doc.name+" inverse",doc.after.utf8.slice(0,b.at_utf16)+b.insert_utf8+doc.after.utf8.slice(b.at_utf16+b.remove_utf8.length)===doc.before.utf8);}
 for(const [label,doc,key]of [["project",I.contracts,"whole_suppliers"],["SDK",I.standard,"whole_sources"]]){
  for(const w of doc[key])ck(label+" "+w.module+" whole source",pe(H.textPin(w.full_source_utf8),w.source));
  for(const r of doc.contracts){const w=doc[key].find(w=>w.module===r.module);ck(r.qualified_name+" exact defining owner",w&&pe(w.source,r.source));decl(r,w.full_source_utf8,r.qualified_name);ck(r.qualified_name+" public imported declaration",!r.private);}
 }
 const seen=new Set();
 for(const n of I.closure.nodes){
  ck(n.module+" whole source",pe(H.textPin(n.full_source_utf8),n.source));
  const ims=[...n.full_source_utf8.matchAll(/^import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);ck(n.module+" exact imports",eq(ims,n.imports));
  for(const im of ims.filter(m=>m.startsWith("P196.")))ck(n.module+" earlier import "+im,seen.has(im));
  if(n.object){const p=I.providers.providers[n.qualification.path[1]];ck(n.module+" exact adopted source",p.module===n.module&&pe(p.source,n.source));ck(n.module+" exact adopted object",pe(p.object,n.object));ck(n.module+" full original scope",eq(p,n.qualification.complete_original_scope));}
  else ck(n.module+" fresh source",!I.context.excluded_source_ids.includes(n.source.git_blob));
  seen.add(n.module);
 }
 ck("138 snapshot retained",I.providers.providers.length===138);ck("1044 snapshot retained",I.context.count===1044);
 ck("16-node closure",I.closure.nodes.length===16);ck("14 admitted providers",I.closure.nodes.filter(n=>n.object).length===14);
 const g=I.closure.nodes.find(n=>n.module==="P196.OriginalMotifGeometricValue");
 ck("Geo pending exact API source",pe(I.geo_API.subject.source,g.source));ck("Geo peer source",pe(I.geo_peer.source,g.source));ck("Geo peer driver",pe(I.geo_peer.driver,g.driver));ck("Geo peer API",pe(I.geo_peer.API,g.API));ck("Geo closed source peer",I.geo_peer.status==="COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING"&&I.geo_peer.findings.length===0);
 ck("BaseSafety admitted",!!I.closure.nodes.find(n=>n.module==="P196.OriginalMotifBaseSafety").object);
 const h=row.full_public_type;
 for(const s of ["Canonical (Lychrel196.orbit 196 21) d 12","foldPrefix 12 (columnSum d 12) = a.word 0","V (a.word 0) = Lychrel196.orbit 196 22","V (a.word 0) = 450822227944","e.port = (⟨0,1,1,-1,true⟩ : State)","e.finish = e.port","e.added = 0","centralDefect a = 0 ∧ centralDefect b = 0","Ready (a.word k)","stepWord (a.word k) = b.word k","¬ FiniteBad (b.word k)"])ck("retained "+s,h.includes(s));
 ck("no global conclusion",!h.includes("Decimal196Conjecture")&&!h.includes("IsLychrel")&&!h.includes("MotifDynamics"));
 ck("public base safety transport",S.includes("frame_finiteBad_iff_base zeroInput k")&&S.includes("frame_finiteBad_iff_base zeroOutput k"));
 ck("original edge theorem",S.includes("motif_edge_sound zeroEdge k"));
 const w=I.evidence.witness;
 ck("evidence source",pe(I.evidence.source,I.source_pin));ck("evidence driver",pe(I.evidence.driver,I.driver_pin));
 ck("exact21-to22 indices",w.input_index===21&&w.output_index===22);
 ck("one supplied arithmetic step",BigInt(w.input)+BigInt(w.input.split("").reverse().join(""))===BigInt(w.output));
 ck("literal folded coefficients",eq(w.pairs,[4,4,9,17,11,11])&&w.center===null);
 ck("canonical little endian digits",eq(w.input.split("").reverse().map(Number),[3,1,9,8,2,9,2,9,9,0,3,1]));
 return {schema:"P196_ZERO_DEFECT_ENTRY_STATIC_AND_PEER_CHECKS_V1",status:checks.every(c=>c.ok)?"PASS":"FAIL",checks,counts:{comparisons:checks.length,passed:checks.filter(c=>c.ok).length,findings:checks.filter(c=>!c.ok).length},scope:"Static source/type/definition/authority joins and one supplied finite arithmetic identity. No Lean evaluation or source execution.",execution:{compiler_invocations:0,native_invocations:0,provider_recompilations:0,original_endpoint_calls:0}};
}