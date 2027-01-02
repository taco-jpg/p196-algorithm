function(I,H){
 const eq=(a,b)=>H.equal(a,b),hash=(s,p)=>eq(H.textPin(s),p),checks=[],ck=(b,label)=>checks.push({label,ok:!!b});
 const C=Object.fromEntries(Object.entries(I.raw_documents).map(([k,v])=>[k,JSON.parse(v)]));
 const B=Object.fromEntries(Object.entries(I.prior_raw_documents).map(([k,v])=>[k,v===null?null:JSON.parse(v)]));
 const S=I.source,D=I.driver,A=I.subject,P=I.providers.providers;
 ck(hash(S,A.source),"complete fresh source");ck(hash(D,A.driver),"unchanged complete driver");
 ck(S===I.source_inverse.after_utf8&&I.prior_source===I.source_inverse.before_utf8,"whole measured source inverse bytes");
 ck(D===I.prior_driver,"literal driver");ck(!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(S),"ordinary source");
 const audits=s=>[...s.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
 ck(eq(audits(S),audits(D))&&eq(audits(S),C.TYPES.ordered_axiom_audits),"exact one ordered source/type audit");
 ck(C.DECLARATIONS.declarations.length===26&&C.TYPES.types.length===1,"26 declarations and one complete public type");
 for(const d of C.DECLARATIONS.declarations){
  const b=B.DECLARATIONS.declarations.find(x=>x.name===d.name),q="own "+d.name;
  ck(S.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration,q+" complete extent");
  ck(hash(d.full_declaration,d.declaration_identity)&&hash(d.full_header,d.header_identity),q+" declaration/header identities");
  ck(d.full_header===b.full_header,q+" literal header");
  ck(d.full_declaration.startsWith(d.full_header),q+" header prefix");
  ck(H.textPin(S.slice(0,d.source_start_utf16)).bytes===d.source_start_byte,q+" UTF8 start");
  ck(H.textPin(S.slice(0,d.source_end_utf16)).bytes===d.source_end_byte,q+" UTF8 end");
  if(!I.changed_bodies.includes(d.name))ck(d.full_declaration===b.full_declaration,q+" literal unaffected body");
 }
 for(const t of C.TYPES.types){
  const b=B.TYPES.types.find(x=>x.name===t.name),d=C.DECLARATIONS.declarations.find(x=>x.name===t.name);
  for(const k of ["complete_source_type","complete_imported_type","complete_imported_example","type_identity","example_identity","axiom_audit"])ck(eq(t[k],b[k]),"literal public "+k);
  ck(d.full_header===t.complete_source_type,"public source header");
  ck(D.slice(t.driver_start_utf16,t.driver_end_utf16)===t.complete_imported_example,"complete current imported example");
  ck(S.slice(t.source_start_utf16,t.source_end_utf16)===t.complete_source_type,"current complete type extent");
  ck(H.textPin(S.slice(0,t.source_start_utf16)).bytes===t.source_start_byte&&H.textPin(S.slice(0,t.source_end_utf16)).bytes===t.source_end_byte,"current type UTF8 extents");
  ck(hash(t.complete_imported_example,t.example_identity)&&hash(t.complete_imported_type,t.type_identity),"full type/example identities");
 }
 const M=new Map(C.CLOSURE.nodes.map(n=>[n.module,n]));
 ck(P.length===180,"actual180 authority");ck(C.CLOSURE.nodes.length===36,"36 complete modules");
 ck(C.QUALIFICATION.qualified_parent_rows.length===35,"35 qualified imports");
 for(const n of C.CLOSURE.nodes){
  const q="module "+n.module,b=B.CLOSURE.nodes.find(x=>x.module===n.module);
  ck(hash(n.full_source_utf8,n.source),q+" full source");
  ck(eq(n.imports,b.imports),q+" literal import list");
  ck(C.CLOSURE.topological_order[n.index]===n.module,q+" complete topological index");
  for(const imp of n.imports.filter(x=>x.startsWith("P196."))){ck(M.has(imp),q+" import "+imp);ck(M.get(imp)?.index<n.index,q+" prior "+imp);}
  if(n.module===A.module){ck(n.full_source_utf8===S&&n.object===null,q+" fresh uncompiled");continue;}
  const i=n.qualification.path[1],r=P[i];
  ck(Number.isInteger(i)&&i>=0&&i<P.length,q+" exact valid row");
  ck(r?.module===n.module,q+" module-selected row");
  ck(eq(r,n.qualification.complete_original_scope),q+" complete accepted scope");
  ck(eq(r?.source,n.source)&&eq(r?.object,n.object),q+" retained source/object");
  ck(n.full_source_utf8===b.full_source_utf8,q+" literal supplier bytes");
 }
 ck(eq(C.CLOSURE.edges,B.CLOSURE.edges)&&eq(C.CLOSURE.standard_edges,B.CLOSURE.standard_edges),"literal complete dependency edges");
 for(const [tag,sdk]of[["CONTRACTS",false],["SDK",true]]){
  const W=new Map(C[tag].whole_sources.map(w=>[w.module,w]));
  for(const w of W.values())ck(hash(w.full_source_utf8,w.source),tag+" complete whole "+w.module);
  for(const r of C[tag].contracts){
   const w=W.get(r.module),b=B[tag].contracts.find(x=>x.qualified_name===r.qualified_name),q=tag+" "+r.qualified_name;
   ck(eq(r.source,w?.source),q+" exact source");
   ck(w.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration,q+" complete defining declaration");
   ck(r.full_declaration===b.full_declaration&&r.full_header===b.full_header,q+" literal entire contract");
   ck(hash(r.full_declaration,r.declaration_identity)&&hash(r.full_header,r.header_identity),q+" identities");
   ck(H.textPin(w.full_source_utf8.slice(0,r.source_start_utf16)).bytes===r.source_start_byte,q+" UTF8 start");
   ck(H.textPin(w.full_source_utf8.slice(0,r.source_end_utf16)).bytes===r.source_end_byte,q+" UTF8 end");
   if(sdk)ck(/leanprover\/lean4\/(?:blob\/)?v4\.19\.0\/src\//.test(r.official_url),q+" exact official SDK");
   else ck(eq(r.current_qualification,M.get(r.module).qualification),q+" current owner");
  }
 }
 ck(eq(C.SDK.contracts,B.SDK.contracts)&&eq(C.SDK.whole_sources,B.SDK.whole_sources),"all SDK contract and source bytes literal");
 for(const r of C.REUSE.adapters){
  ck(S.slice(...r.source_extent)===r.whole_declaration,"literal current donor "+r.name);
  ck(C.REUSE.qualified_donor.full_source_utf8.slice(...r.donor_extent)===r.whole_declaration,"literal whole donor "+r.name);
  ck(hash(r.whole_declaration,r.declaration_identity),"literal donor identity "+r.name);
 }
 const rd=C.REUSE.qualified_donor,ri=rd.path[1];
 ck(P[ri]?.module===rd.module&&eq(P[ri],rd.complete_original_scope),"complete exact current donor qualification");
 const f=C.REUSE.reviewed_phase_fragment;
 ck(S.slice(...f.own_extent)===f.full_fragment,"literal current reviewed phase fragment");
 ck(f.full_source_utf8.slice(...f.source_extent)===f.full_fragment,"literal complete phase donor");
 ck(hash(f.full_fragment,f.identity)&&f.imported===false,"no private or pending fragment import");
 for(const item of I.inverse_index.documents){
  const n=item.document,b=I.prior_raw_documents[n]??null,a=I.raw_documents[n];
  const iv={schema:"complete_metadata_successor_inverse_v1",document:n,before:b===null?null:H.textPin(b),after:H.textPin(a),full_before_utf8:b,full_after_utf8:a,scope:"Exact measured-source/current180 metadata successor. Complete old bytes are retained; own mathematical statements and driver remain literal."};
  ck(hash(JSON.stringify(iv,null,2)+"\n",item.inverse),"whole metadata inverse "+n);
 }
 ck(C.SOURCE_PACKET.subject.full_source_utf8===S&&C.SOURCE_PACKET.subject.full_driver_utf8===D,"complete source packet bytes");
 ck(eq(C.EVIDENCE.predecessor_source,I.source_inverse.before)&&eq(C.EVIDENCE.fresh_source,A.source),"exact rejection/successor binding");
 ck(C.EVIDENCE.full_original_diagnostic_utf8===I.diagnostic,"complete original saved diagnostic");
 return {schema:"complete_measured_repair_metadata_checks_v1",subject:A,comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok).map(x=>x.label),scope:"Finite exact source/type/contract/owner/whole inverse joins. The retained whole proof review and narrow measured-source peer supply the mathematical review; no Lean elaboration or native evaluation.",execution:{source_compiler_invocations:0,imported_driver_invocations:0,native_invocations:0,original_endpoint_requests:0,ref_mutations:0}};
}