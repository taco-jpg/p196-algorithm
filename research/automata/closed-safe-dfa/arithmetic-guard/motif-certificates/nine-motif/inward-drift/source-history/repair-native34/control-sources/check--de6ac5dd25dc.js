function audit(input,rawByBlob,H) {
 const raw=k=>{const p=input.documents[k],s=rawByBlob[p.git_blob];if(typeof s!=="string")throw Error("Missing exact document "+k);if(!H.equal(H.textPin(s),p))throw Error("Wrong document identity "+k);return s;};
 const obj=k=>JSON.parse(raw(k));
 const docs={};for(const n of ["DECLARATIONS","TYPES","CONTRACTS","SDK","CLOSURE","QUALIFICATION","REUSE","ADDITION","SOURCE_PACKET"])docs[n]=obj(n);
 const beforeDeclarations=obj("OLD_DECLS");
 const I={source:raw("SOURCE"),driver:raw("DRIVER"),subject:input.subject,docs,providers:obj("PROVIDERS"),previousProviders:obj("PREVIOUS_PROVIDERS"),parentAPIs:{[input.parent_module]:obj("PARENT_API")},parentPeers:{[input.parent_module]:obj("PARENT_PEER")},beforeSource:raw("OLD_SOURCE"),beforeDriver:raw("DRIVER"),beforeSubject:beforeDeclarations.subject,beforeDeclarations,beforeTypes:obj("OLD_TYPES"),beforeSDK:obj("OLD_SDK"),sourceInverse:obj("INVERSE"),originalReceipt:obj("RECEIPT"),originalRejection:obj("QUALIFIED_REJECTION"),originalDiagnostic:raw("DIAGNOSTIC"),failurePins:{diagnostic:input.documents.DIAGNOSTIC,receipt:input.documents.RECEIPT,rejection:input.documents.QUALIFIED_REJECTION},execution:input.execution};
 return (function(I,H){
 const rows=[],eq=(a,b)=>H.equal(a,b),check=(b,label)=>rows.push({label,ok:!!b}),hash=(s,p)=>eq(H.textPin(s),p);
 const S=I.source,D=I.driver,A=I.subject,C=I.docs;
 const audit=s=>[...s.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
 check(hash(S,A.source),"complete source identity");check(hash(D,A.driver),"complete driver identity");
 check(!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(S),"ordinary source forbidden-token check");
 check(eq(audit(S),C.TYPES.types.map(t=>t.axiom_audit)),"source ordered audits");
 check(eq(audit(D),audit(S)),"complete driver ordered audits");
 check(C.DECLARATIONS.declarations.length===26,"26 complete declarations");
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
 check(nodes.length===45&&M.size===45,"45 complete unique modules");check(P.length===192,"current192 authority");
 check(nodes.filter(n=>n.status==="ACTUAL192_QUALIFIED_SOURCE_AND_IMPORTED_TYPES").length===43,"43 current qualified imports");
 check(nodes.filter(n=>n.status==="PENDING_REVIEWED_PARENT").length===1,"one reviewed pending parent import");
 for(const n of nodes){
  const p="module "+n.module;check(hash(n.full_source_utf8,n.source),p+" whole source");
  const imports=[...n.full_source_utf8.matchAll(/^import\s+([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  check(eq(imports,n.imports),p+" exact imports");check(C.CLOSURE.topological_order[n.index]===n.module,p+" topological identity");
  for(const m of imports.filter(x=>x.startsWith("P196."))){check(M.has(m),p+" included "+m);check(M.get(m)?.index<n.index,p+" prior "+m);}
  if(n.status==="ACTUAL192_QUALIFIED_SOURCE_AND_IMPORTED_TYPES"){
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
 check(C.SDK.contracts.find(r=>r.qualified_name==="Nat").full_header==="inductive Nat","Nat complete defining header");
 for(const r of C.REUSE.literal_private_declarations){
  const n=M.get(r.module),p="literal donor "+r.name;
  check(n.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration,p+" whole original");
  check(S.slice(r.target_start_utf16,r.target_end_utf16)===r.full_declaration,p+" whole current copy");
  check(hash(r.full_declaration,r.declaration_identity),p+" declaration identity");
  check(eq(r.qualification,n.qualification),p+" retained exact donor scope");
 }
 check(C.QUALIFICATION.qualified_parent_rows.length===43&&C.QUALIFICATION.pending_parent.module==="P196.OriginalMotifNineProductiveContraction","qualified/pending scope counts");
 check(C.ADDITION.full_after_utf8===S&&C.ADDITION.full_driver_utf8===D,"whole addition complete bytes");
 check(C.SOURCE_PACKET.subject.full_source_utf8===S&&C.SOURCE_PACKET.subject.full_driver_utf8===D,"source packet complete bytes");

 check(C.SDK.contracts.find(r=>r.qualified_name==="Nat.pow_le_pow_right").full_header.endsWith("i ≤ j → n^i ≤ n^j"),"equation-defined Nat power comparison complete header");
 check(C.REUSE.literal_private_declarations.length===14,"14 literal complete private donors");
 for(const g of C.SDK.generated_declaration_bindings){const r=C.SDK.contracts[g.contract_index];check(!!r&&r.qualified_name===g.owner,"generated SDK owner "+g.name);}
 check(C.QUALIFICATION.prior189_rows_literal,"literal actual189 prefix in actual192");

 check(eq(I.previousProviders.providers,P.slice(0,189)),"all 189 prior provider rows literal");
 check(hash(I.beforeSource,I.beforeSubject.source),"rejected source complete identity");
 check(hash(I.beforeDriver,I.beforeSubject.driver)&&I.beforeDriver===D,"unchanged full driver bytes");
 check(I.beforeDeclarations.declarations.length===26,"prior complete 26 declarations");
 const changed=new Set(["cap_width_flat","cap_width_growth","cap_flat_value","cap_growth_value"]);
 for(const d of C.DECLARATIONS.declarations){
  const old=I.beforeDeclarations.declarations.find(x=>x.name===d.name),p="measured repair "+d.name;
  check(!!old&&old.full_header===d.full_header,p+" literal complete header");
  check(!!old&&old.private===d.private&&old.kind===d.kind,p+" visibility and declaration kind");
  if(!changed.has(d.name))check(old.full_declaration===d.full_declaration,p+" literal unaffected whole body");
 }
 for(const t of C.TYPES.types){const old=I.beforeTypes.types.find(x=>x.name===t.name),p="retained type "+t.name;
  check(old.complete_source_type===t.complete_source_type,p+" source statement");
  check(old.complete_imported_type===t.complete_imported_type,p+" complete imported type");
  check(old.complete_imported_example===t.complete_imported_example,p+" literal driver example");
  check(old.axiom_audit===t.axiom_audit,p+" ordered audit identity");
 }
 const V=I.sourceInverse;
 check(V.full_before_source_utf8===I.beforeSource&&V.full_after_source_utf8===S,"whole inverse complete before/after");
 check(V.edits.length===8,"eight exact measured repair regions");
 let forward=I.beforeSource;
 for(const [j,e]of V.edits.entries()){
  check(forward.slice(e.sequential_start_utf16,e.sequential_start_utf16+e.before.length)===e.before,"inverse region "+j+" exact before");
  check(hash(e.before,e.before_identity)&&hash(e.after,e.after_identity),"inverse region "+j+" exact text digests");
  forward=forward.slice(0,e.sequential_start_utf16)+e.after+forward.slice(e.sequential_start_utf16+e.before.length);
 }
 check(forward===S,"complete forward source reconstruction");
 let reverse=S;
 for(const [j,e]of [...V.edits].reverse().entries()){
  check(reverse.slice(e.sequential_start_utf16,e.sequential_start_utf16+e.after.length)===e.after,"reverse region "+j+" exact after");
  reverse=reverse.slice(0,e.sequential_start_utf16)+e.before+reverse.slice(e.sequential_start_utf16+e.after.length);
 }
 check(reverse===I.beforeSource,"complete reverse source reconstruction");
 check(eq(C.SDK.contracts.slice(0,56),I.beforeSDK.contracts),"all 56 previous SDK contracts literal");
 check(C.SDK.contracts.length===58&&C.SDK.whole_sources.length===13,"58 complete SDK contracts and 13 whole sources");
 for(const name of ["Option.map","Option.toList"]){
  const r=C.SDK.contracts.find(x=>x.qualified_name===name);check(!!r&&r.full_header.includes("def "),"direct terminal defining contract "+name);
 }
 check(I.originalReceipt.status==="REJECTED"&&I.originalReceipt.exit_code===1,"original source receipt is rejected");
 check(I.originalRejection.status==="REJECTED"&&I.originalRejection.usable_fresh_object===false,"original source supplies no usable object");
 check(hash(I.originalDiagnostic,I.failurePins.diagnostic),"exact original diagnostic identity");
 check(I.originalDiagnostic.includes("cap_growth_value")||I.originalDiagnostic.includes(":348:"),"growth ledger measured failure retained");
 check(I.originalDiagnostic.includes(":172:")&&I.originalDiagnostic.includes(":185:"),"both measured width failures retained");
 check(I.originalDiagnostic.includes(":224:")&&I.originalDiagnostic.includes(":242:")&&I.originalDiagnostic.includes(":291:")&&I.originalDiagnostic.includes(":306:"),"four measured terminal failures retained");
 check(I.originalDiagnostic.includes(":269:")&&I.originalDiagnostic.includes(":348:"),"two measured induction failures retained");
 check(A.source.git_blob!==I.beforeSubject.source.git_blob,"fresh source distinct from rejected source");
 check(I.execution.source_compiler_invocations===0&&I.execution.native_invocations===0&&I.execution.original_endpoint_requests===0&&I.execution.ref_mutations===0,"no execution or endpoint/ref action");
 return {schema:"finite_static_complete_source_type_contract_checks_v1",subject:A,comparisons:rows.length,checks:rows,findings:rows.filter(r=>!r.ok).map(r=>r.label),scope:"Pure exact bytes, complete defining contracts, public types, ordered audits, imports and authority scopes. No Lean elaboration or native evaluation.",source_compiler_invocations:0,imported_driver_invocations:0,native_invocations:0,grid_evaluations:0,ref_mutations:0};
})(I,H);
}
