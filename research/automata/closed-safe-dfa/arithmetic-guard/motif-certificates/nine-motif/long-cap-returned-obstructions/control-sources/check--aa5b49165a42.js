function(I,H){
 const rows=[],eq=H.equal,check=(b,label)=>rows.push({label,ok:!!b}),pin=(s,p)=>eq(H.textPin(s),p);
 const S=I.source,D=I.driver,A=I.subject,C=I.docs;
 const audits=s=>[...s.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
 check(pin(S,A.source),"whole source identity");check(pin(D,A.driver),"whole driver identity");
 check(!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(S),"ordinary source gate");
 check(eq(audits(S),C.TYPES.types.map(x=>x.axiom_audit)),"source audit order");check(eq(audits(D),audits(S)),"driver audit order");
 check(C.DECLARATIONS.declarations.length===3&&C.TYPES.types.length===2,"three declarations and two complete public types");
 for(const r of C.DECLARATIONS.declarations){
  const k="declaration "+r.name;check(S.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration,k+" full extent");check(r.full_declaration.startsWith(r.full_header),k+" complete header");check(pin(r.full_header,r.header_identity)&&pin(r.full_declaration,r.declaration_identity),k+" identities");check(H.textPin(S.slice(0,r.source_start_utf16)).bytes===r.source_start_byte&&H.textPin(S.slice(0,r.source_end_utf16)).bytes===r.source_end_byte,k+" UTF8 extents");check(eq(r.source,A.source),k+" current source");
 }
 for(const t of C.TYPES.types){
  const k="type "+t.name,r=C.DECLARATIONS.declarations.find(x=>x.name===t.name);
  check(!!r&&!r.private&&t.complete_source_type===r.full_header,k+" whole public header");
  check(S.slice(t.source_start_utf16,t.source_end_utf16)===t.complete_source_type,k+" source extent");
  check(D.slice(t.driver_start_utf16,t.driver_end_utf16)===t.complete_imported_example,k+" literal complete example");
  check(pin(t.complete_imported_type,t.type_identity)&&pin(t.complete_imported_example,t.example_identity),k+" full identities");
  const header=t.complete_source_type.replace(/^theorem\s+\S+\s*/,""),norm=s=>s.replace(/\s+/g,"");
  check(norm(header)===norm(t.complete_driver_type_header),k+" all explicit binder and conclusion tokens");
  let depth=0,at=-1;for(let j=0;j<header.length;j++){if("({[".includes(header[j]))depth++;else if(")}]".includes(header[j]))depth--;else if(header[j]===":"&&depth===0){at=j;break;}}
  check(at>=0&&norm("∀ "+header.slice(0,at).trim()+","+header.slice(at+1))===norm(t.complete_imported_type),k+" canonical complete universal closure");
  check(t.complete_imported_example.trim().endsWith(t.qualified_name+" n p hp f e hreturn hinput"),k+" complete theorem application");
  check(H.textPin(D.slice(0,t.driver_start_utf16)).bytes===t.driver_start_byte&&H.textPin(D.slice(0,t.driver_end_utf16)).bytes===t.driver_end_byte,k+" driver UTF8 extents");
 }
 const nodes=C.CLOSURE.nodes,M=new Map(nodes.map(x=>[x.module,x])),P=I.providers.providers;
 check(nodes.length===29&&M.size===29,"complete29 module graph");check(P.length===185,"actual185 authority");
 check(nodes.filter(x=>x.status==="ACTUAL185_QUALIFIED_SOURCE_AND_IMPORTED_TYPES").length===27,"27 qualified imports");check(nodes.filter(x=>x.status==="PENDING_REVIEWED_PARENT").length===1,"one reviewed pending import");
 for(const n of nodes){
  const k="module "+n.module;check(pin(n.full_source_utf8,n.source),k+" whole source");const imports=[...n.full_source_utf8.matchAll(/^import\s+([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));check(eq(imports,n.imports),k+" complete import list");check(C.CLOSURE.topological_order[n.index]===n.module,k+" exact topological index");
  for(const x of imports.filter(x=>x.startsWith("P196."))){check(M.has(x)&&M.get(x).index<n.index,k+" prior "+x);}
  if(n.status==="ACTUAL185_QUALIFIED_SOURCE_AND_IMPORTED_TYPES"){
   const q=n.qualification,j=q.path[1],r=P[j];check(Number.isInteger(j)&&j>=0&&j<P.length&&r.module===n.module,k+" module-selected authority locator");check(eq(r,q.complete_original_scope),k+" whole provider scope");check(eq(r.source,n.source)&&eq(r.object,n.object),k+" exact source and object");check(eq(q.authority,C.CLOSURE.current_authority.providers),k+" current authority");
  }else if(n.status==="PENDING_REVIEWED_PARENT"){
   const q=n.qualification,a=I.parentAPI,r=I.parentPeer;check(eq(a.subject.source,n.source)&&eq(r.subject.source,n.source),k+" exact reviewed source");check(eq(a.subject.driver,q.driver)&&eq(r.subject.driver,q.driver),k+" exact complete driver");check(eq(r.subject.API,q.API),k+" exact API peer binding");check(n.object===null&&q.object===null&&r.findings.length===0,k+" pending object and closed review");
  }else check(n.module===A.module&&n.object===null,k+" own pending");
 }
 for(const tag of ["CONTRACTS","SDK"]){
  const W=new Map(C[tag].whole_sources.map(x=>[x.module,x]));for(const w of W.values())check(pin(w.full_source_utf8,w.source),tag+" whole "+w.module);
  for(const r of C[tag].contracts){const k=tag+" "+r.qualified_name,w=W.get(r.module);check(!!w&&eq(w.source,r.source),k+" full owner");check(w.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration,k+" whole declaration");check(r.full_declaration.startsWith(r.full_header),k+" complete header");check(pin(r.full_declaration,r.declaration_identity)&&pin(r.full_header,r.header_identity),k+" identities");check(H.textPin(w.full_source_utf8.slice(0,r.source_start_utf16)).bytes===r.source_start_byte&&H.textPin(w.full_source_utf8.slice(0,r.source_end_utf16)).bytes===r.source_end_byte,k+" UTF8 extents");if(tag==="CONTRACTS")check(eq(r.current_qualification,M.get(r.module).qualification),k+" current owner");else check(/^https:\/\/(?:raw\.githubusercontent\.com\/leanprover\/lean4\/v4\.19\.0\/src\/|github\.com\/leanprover\/lean4\/blob\/v4\.19\.0\/src\/)/.test(r.official_url),k+" official release");}
 }
 check(C.QUALIFICATION.qualified_parent_rows.length===27,"all27 qualified rows included");check(C.CONTRACTS.contracts.length===7&&C.SDK.contracts.length===5,"complete contract counts");
 check(eq(I.Root_packet.source,A.source)&&I.Root_packet.driver_raw===D&&I.Root_packet.full_declarations.every(r=>S.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration),"Root exact original subject");
 check(C.ADDITION.full_after_utf8===S&&C.ADDITION.full_driver_utf8===D,"complete source addition");
 check(C.REUSE.private_adapters.length===0,"no copied private proof adapters");
 return {schema:"P196_COMPLETE_SOURCE_TYPE_STATIC_REVIEW_v1",subject:A,comparisons:rows.length,checks:rows,findings:rows.filter(r=>!r.ok).map(r=>r.label),scope:"Pure exact-source/type/defining-contract/import/current-authority checks; no Lean elaboration or native execution.",execution:{native_invocations:0,source_compiler_invocations:0,imported_driver_invocations:0,ref_mutations:0}};
}