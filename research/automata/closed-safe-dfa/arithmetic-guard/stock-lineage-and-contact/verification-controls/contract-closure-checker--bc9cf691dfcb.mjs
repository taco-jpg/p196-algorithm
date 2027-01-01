export default function verifyContractsAndClosure(X,H){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>H.canonical(a)===H.canonical(b),pin=(a,b)=>!!a&&!!b&&["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
 const at=(o,path)=>path.reduce((v,k)=>v?.[k],o);
 const T=X.table,P=new Map(X.expected_pool.map(r=>[r.module,r]));
 ck("current54 exact distinct provider count",T.providers.length===54&&new Set(T.providers.map(r=>r.module)).size===54);
 ck("current54 total object bytes",T.providers.reduce((n,r)=>n+r.object.bytes,0)===37465576&&T.counts.providers===54&&T.counts.object_bytes===37465576);
 ck("table actual32/current953 authority",pin(T.adoption,X.adoption.pin)&&pin(T.current953,X.context.pin));
 for(const r of T.providers){const e=P.get(r.module);ck("current54 exact source/object/imports "+r.module,!!e&&pin(r.source,e.source)&&pin(r.object,e.object)&&eq(r.imports,e.imports));}
 for(const r of X.prior_graph.providers){
  const t=T.providers.find(z=>z.module===r.module);
  ck("prior scope kind retained "+r.module,t.kind===r.kind);
 }
 for(const a of X.adoption.doc.source_and_type_admissions){
  const t=T.providers.find(z=>z.module===a.module);
  ck("actual32 entire admission row retained "+a.module,Object.keys(a).every(k=>eq(t[k],a[k])));
 }
 const guards=T.providers.find(r=>r.module==="P196.PaperAffineDynamics.Guards");
 ck("Guards retains narrower qualification scope",guards.kind==="UNCHANGED_ACCEPTED_SOURCE_FRESH_DEPENDENCY_ARTIFACT_NAMED_AUDIT_PASS"&&guards.new_full_public_type_credit===0&&guards.original_qualification_scope_unchanged===true);
 for(const S of X.subjects){
  const A=S.api,tag=S.label,C=A.direct_defining_contracts,K=A.complete_source_closure,E=S.cone;
  ck(tag+" exact complete contracts count",C.contracts.length===C.count&&C.count===S.contract_count);
  for(const c of C.contracts){
   const raw=X.source_texts[c.source.git_blob],p=tag+" contract "+c.qualified_name;
   ck(p+" exact current full source",typeof raw==="string"&&pin(H.textPin(raw),c.source));
   ck(p+" exact full declaration extent",raw.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
   ck(p+" full header and identities",c.full_declaration.startsWith(c.full_header)&&pin(H.textPin(c.full_header),c.header_identity)&&pin(H.textPin(c.full_declaration),c.declaration_identity));
   const q=c.current_qualification,row=at(T,q.path);
   ck(p+" exact current qualified owner",pin(q.document,X.table_pin)&&!!row&&row.module===c.module&&pin(row.source,c.source)&&!!row.object&&c.current_owner_status==="ACTUAL54_PROVIDER_EXACT_PRIOR_QUALIFICATION_SCOPE_PRESERVED");
  }
  ck(tag+" closure refers exact54 table",pin(K.reference,X.table_pin));
  const rows=new Map(K.modules.map(r=>[r.module,r])),expected=new Set([...E.providers.map(r=>r.module),A.subject.module]);
  ck(tag+" exact complete closure set",rows.size===E.total_modules&&K.modules.length===E.total_modules&&eq([...rows.keys()].sort(),[...expected].sort()));
  for(const e of E.providers){
   const r=rows.get(e.module),p=tag+" closure "+e.module;
   ck(p+" exact qualified source/object/imports",!!r&&pin(r.source,e.source)&&pin(r.object,e.object)&&eq(r.imports,e.imports)&&r.status==="ACTUAL_QUALIFIED_PRIOR_SCOPE_PRESERVED");
   const q=r.qualification_locator,original=at(T,q.path);
   ck(p+" exact table qualification locator",pin(q.document,X.table_pin)&&original.module===r.module&&pin(original.source,r.source)&&pin(original.object,r.object));
  }
  const own=rows.get(A.subject.module);
  ck(tag+" own fresh identity remains uncompiled",pin(own.source,S.source.pin)&&own.object===null&&own.status==="MEASURED_REPAIR_SOURCE_ONLY_UNCOMPILED"&&eq(own.imports,E.imports));
  ck(tag+" own inverse qualification",pin(own.qualification_locator.document,S.inverse_pin)&&eq(own.qualification_locator.path,["after"]));
  const pos=new Map(K.topological_order.map((m,i)=>[m,i]));
  ck(tag+" exact topological vertex set",K.topological_order.length===rows.size&&pos.size===rows.size&&eq([...pos.keys()].sort(),[...rows.keys()].sort()));
  ck(tag+" complete import topology and no missing supplier",K.modules.every(r=>r.imports.every(m=>m==="Std"||(rows.has(m)&&pos.get(m)<pos.get(r.module)))));
  ck(tag+" source-only/available counts exact",A.counts.artifact_available_rows===E.provider_count&&A.counts.source_only_rows===1&&A.counts.source_modules===E.total_modules);
  ck(tag+" current adoption context table",pin(A.current_authority.guard32_adoption,X.adoption.pin)&&pin(A.current_authority.current953,X.context.pin)&&pin(A.current_authority.qualified54,X.table_pin));
  ck(tag+" exact original failure/inverse link",pin(A.proof_delta.whole_inverse,S.inverse_pin)&&pin(A.proof_delta.measured_original32_stdout,S.stdout_pin)&&A.proof_delta.public_headers_changed===0&&A.proof_delta.driver_bytes_changed===0&&A.proof_delta.sites===1);
  ck(tag+" bounded body peer retained",pin(A.independent_source_review.current_body_peer,X.body_peer)&&A.independent_source_review.native_admission===false);
  for(const a of A.literal_private_adapter_copies){
   const p=tag+" literal local adapter "+a.name,raw=X.source_texts[a.current_parent_source.git_blob];
   ck(p+" parent full extent",raw.slice(...a.current_parent_span)===a.full_declaration);
   ck(p+" current own extent",S.source.raw.slice(...a.current_span)===a.full_declaration&&pin(a.current_source,S.source.pin));
   ck(p+" exact identity",pin(H.textPin(a.full_declaration),a.identity));
  }
 }
 return {schema:"P196_ORIGINAL32_REPAIR_CURRENT_CONTRACT_CLOSURE_CHECKS_V1",comparisons:checks.length,findings:checks.filter(c=>!c.pass),checks};
}
