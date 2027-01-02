function(I,H){
 const rows=[],eq=(a,b)=>H.equal(a,b),check=(b,label)=>rows.push({label,ok:!!b}),hash=(s,p)=>eq(H.textPin(s),p);
 const S=I.source,D=I.driver,A=I.subject,C=I.docs;
 const audit=s=>[...s.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
 check(hash(S,A.source),"complete source identity");check(hash(D,A.driver),"complete driver identity");
 check(!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(S),"ordinary source forbidden-token check");
 check(eq(audit(S),C.TYPES.types.map(t=>t.axiom_audit)),"source ordered audits");
 check(eq(audit(D),audit(S)),"complete driver ordered audits");
 check(C.DECLARATIONS.declarations.length===38,"38 complete declarations");
 check(C.TYPES.types.length===3&&audit(S).length===3,"three full types and audits");
 for(const d of C.DECLARATIONS.declarations){
  const p="declaration "+d.name;
  check(S.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration,p+" whole extent");
  check(hash(d.full_declaration,d.declaration_identity),p+" whole digest");
  check(hash(d.full_header,d.header_identity),p+" header digest");
  check(d.full_declaration.startsWith(d.full_header),p+" exact header prefix");
  check(H.textPin(S.slice(0,d.source_start_utf16)).bytes===d.source_start_byte,p+" UTF8 start");
  check(H.textPin(S.slice(0,d.source_end_utf16)).bytes===d.source_end_byte,p+" UTF8 end");
  check(eq(d.source,A.source),p+" owner");
 }
 for(const t of C.TYPES.types){
  const d=C.DECLARATIONS.declarations.find(d=>d.name===t.name),p="type "+t.name;
  check(!!d&&!d.private,p+" public declaration");check(t.complete_source_type===d.full_header,p+" complete header");
  check(D.slice(t.driver_start_utf16,t.driver_end_utf16)===t.complete_imported_example,p+" complete imported example");
  check(hash(t.complete_imported_type,t.type_identity),p+" type identity");check(hash(t.complete_imported_example,t.example_identity),p+" example identity");
  check(t.complete_imported_example.endsWith("@"+t.qualified_name),p+" explicit complete theorem constant");
  check(H.textPin(D.slice(0,t.driver_start_utf16)).bytes===t.driver_start_byte,p+" driver UTF8 start");
  check(H.textPin(D.slice(0,t.driver_end_utf16)).bytes===t.driver_end_byte,p+" driver UTF8 end");
  const h=t.complete_source_type.replace(/^theorem\s+\S+\s*/,"");let depth=0,pos=-1;
  for(let j=0;j<h.length;j++){if("({[".includes(h[j]))depth++;else if(")}]".includes(h[j]))depth--;else if(h[j]===":"&&depth===0){pos=j;break;}}
  check(pos>=0,p+" outer binder delimiter");
  check(("∀ "+h.slice(0,pos).trim()+","+h.slice(pos+1)).replace(/\s+/g,"")===t.complete_imported_type.replace(/\s+/g,""),p+" every quantified type token");
 }
 const nodes=C.CLOSURE.nodes,M=new Map(nodes.map(n=>[n.module,n])),P=I.providers.providers;
 check(nodes.length===44&&M.size===44,"44 complete unique modules");check(P.length===185,"current185 authority");
 check(nodes.filter(n=>n.status==="QUALIFIED_SOURCE_AND_IMPORTED_TYPE_PROVIDER").length===43,"43 current qualified imports");
 check(nodes.filter(n=>n.status==="PENDING_REVIEWED_PARENT").length===0,"no pending parent imports");
 for(const n of nodes){
  const p="module "+n.module;check(hash(n.full_source_utf8,n.source),p+" whole source");
  const imports=[...n.full_source_utf8.matchAll(/^import\s+([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  check(eq(imports,n.imports),p+" exact imports");check(C.CLOSURE.topological_order[n.index]===n.module,p+" topological identity");
  for(const m of imports.filter(x=>x.startsWith("P196."))){check(M.has(m),p+" included "+m);check(M.get(m)?.index<n.index,p+" prior "+m);}
  if(n.status==="QUALIFIED_SOURCE_AND_IMPORTED_TYPE_PROVIDER"){
   const q=n.qualification,k=q.path[1],r=P[k];
   check(Number.isInteger(k)&&k>=0&&k<P.length,p+" valid exact row locator");
   check(r?.module===n.module,p+" module-selected provider row");
   check(eq(r,q.complete_original_scope),p+" whole original provider scope");
   check(eq(r?.source,n.source)&&eq(r?.object,n.object),p+" exact source and retained object");
   check(eq(q.authority,C.CLOSURE.current_authority.providers),p+" exact authority pin");
  }else if(n.status==="PENDING_REVIEWED_PARENT"){
   const q=n.qualification,a=I.parentAPIs[n.module],r=I.parentPeers[n.module];
   check(!!a&&!!r,p+" complete API and peer");
   check(eq(a.subject.source,n.source)&&eq(r.subject.source,n.source),p+" parent source");
   check(eq(a.subject.driver,q.driver)&&eq(r.subject.driver,q.driver),p+" parent driver");
   check(eq(r.subject.API,q.API),p+" parent peer exact API");
   check(n.object===null&&q.object===null,p+" no admission claim");
   check(r.findings.length===0,p+" closed source review");
  }else check(n.module===A.module&&n.object===null,p+" own uncompiled");
 }
 for(const [tag,isSDK]of[["CONTRACTS",false],["SDK",true]]){
  const W=new Map(C[tag].whole_sources.map(w=>[w.module,w]));
  for(const w of W.values())check(hash(w.full_source_utf8,w.source),tag+" complete whole "+w.module);
  for(const r of C[tag].contracts){
   const w=W.get(r.module),p=tag+" "+r.qualified_name;
   check(!!w,p+" owner");check(eq(w.source,r.source),p+" source pin");
   check(w.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration,p+" whole defining declaration");
   check(r.full_declaration.startsWith(r.full_header),p+" complete literal header");
   check(hash(r.full_declaration,r.declaration_identity)&&hash(r.full_header,r.header_identity),p+" complete identities");
   check(H.textPin(w.full_source_utf8.slice(0,r.source_start_utf16)).bytes===r.source_start_byte,p+" UTF8 start");
   check(H.textPin(w.full_source_utf8.slice(0,r.source_end_utf16)).bytes===r.source_end_byte,p+" UTF8 end");
   if(isSDK)check(/^https:\/\/(?:raw\.githubusercontent\.com\/leanprover\/lean4\/v4\.19\.0\/src\/|github\.com\/leanprover\/lean4\/blob\/v4\.19\.0\/src\/)/.test(r.official_url),p+" exact official release");
   else check(eq(r.current_qualification,M.get(r.module).qualification),p+" exact current owner scope");
  }
 }
 check(C.CONTRACTS.contracts.find(r=>r.name==="certificateState").full_header.endsWith("Nat → Fin p × Nat"),"certificateState complete header");
 check(C.SDK.contracts.find(r=>r.qualified_name==="Fin").full_header.startsWith("@[pp_using_anonymous_constructor]"),"Fin leading attribute");
 check(C.SDK.contracts.find(r=>r.qualified_name==="Nat").full_header==="inductive Nat","Nat complete defining header");
 for(const r of C.REUSE.literal_private_declarations){
  const n=M.get(r.module),p="literal donor "+r.name;
  check(n.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration,p+" whole original");
  check(S.slice(r.target_start_utf16,r.target_end_utf16)===r.full_declaration,p+" whole current copy");
  check(hash(r.full_declaration,r.declaration_identity),p+" declaration identity");
  check(eq(r.current_qualification,n.qualification),p+" retained qualified scope");
 }
 const cr=C.REUSE.literal_core_head_adapter;
 check(cr.donor_declaration.full_declaration===cr.target_declaration.full_declaration,"literal canonical head adapter");
 check(C.REUSE.composition_credit.complete_donor_source_utf8.slice(cr.donor_declaration.source_start_utf16,cr.donor_declaration.source_end_utf16)===cr.target_declaration.full_declaration,"complete canonical donor location");
 check(hash(C.REUSE.composition_credit.complete_donor_source_utf8,C.REUSE.composition_credit.donor_source),"complete canonical donor identity");
 check(C.QUALIFICATION.qualified_parent_rows.length===43&&C.QUALIFICATION.pending_parents.length===0,"qualified/pending scope counts");
 check(C.ADDITION.after.full_source_utf8===S&&C.ADDITION.after.full_driver_utf8===D,"whole addition complete bytes");
 check(C.SOURCE_PACKET.subject.full_source_utf8===S&&C.SOURCE_PACKET.subject.full_driver_utf8===D,"source packet complete bytes");

 const inv=I.source_inverse; let forward=inv.before_utf8;
 for(const e of inv.ordered_edits){check(forward.slice(e.offset_utf16,e.offset_utf16+e.before.length)===e.before,"inverse forward site "+e.name);forward=forward.slice(0,e.offset_utf16)+e.after+forward.slice(e.offset_utf16+e.before.length);}
 check(forward===S&&forward===inv.after_utf8,"whole forward source inverse"); let reverse=S;
 for(const e of [...inv.ordered_edits].reverse()){check(reverse.slice(e.offset_utf16,e.offset_utf16+e.after.length)===e.after,"inverse reverse site "+e.name);reverse=reverse.slice(0,e.offset_utf16)+e.before+reverse.slice(e.offset_utf16+e.after.length);}
 check(reverse===inv.before_utf8,"whole reverse source inverse");check(eq(inv.after,A.source)&&eq(inv.driver,A.driver),"inverse subject pins");
 for(const d of C.DECLARATIONS.declarations){const old=I.prior_declarations.find(x=>x.name===d.name);check(!!old&&d.full_header===old.full_header,"unchanged header "+d.name);if(!["flat_target_value_bound","productive_magnitude_lower"].includes(d.name))check(d.full_declaration===old.full_declaration,"unchanged full declaration "+d.name);}
 check(I.prior_driver===D,"complete prior driver unchanged");check(C.SDK.contracts.find(r=>r.qualified_name==="List.mem_singleton").full_header==="@[simp] theorem mem_singleton {a b : α} : a ∈ [b] ↔ a = b","exact singleton iff contract");
 return {schema:"finite_static_complete_source_type_contract_checks_v1",subject:A,comparisons:rows.length,checks:rows,findings:rows.filter(r=>!r.ok).map(r=>r.label),scope:"Pure exact bytes, complete defining contracts, public types, ordered audits, imports and authority scopes. No Lean elaboration or native evaluation.",source_compiler_invocations:0,imported_driver_invocations:0,native_invocations:0,grid_evaluations:0,ref_mutations:0};
}