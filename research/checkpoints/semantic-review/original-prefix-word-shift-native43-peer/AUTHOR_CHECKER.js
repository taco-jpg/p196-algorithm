function checkScalarPrefixWordShift43(I,H){
 const checks=[],findings=[];const eq=H.equal;
 const ck=(b,n)=>{checks.push({name:n,pass:!!b});if(!b)findings.push({name:n});};
 const pin=(r,p,n)=>ck(eq(H.textPin(r),p),n);
 const s=I.source.raw,d=I.driver.raw,D=I.docs.DECLARATIONS,T=I.docs.TYPES;
 pin(s,I.subject.source,"own source");pin(d,I.subject.driver,"own driver");
 ck(!/\b(sorry|admit|native_decide|unsafe)\b/.test(s+"\n"+d),"ordinary raw source tokens");
 const ds=H.contractDeclarations(s);
 ck(ds.length===10&&ds.filter(x=>!x.private).length===3,"ten declarations three public");
 for(const r of D.declarations){
  const x=ds[r.index];ck(x.name===r.name&&x.private===r.private,"declaration order "+r.index);
  ck(x.full_header===r.full_header&&x.full_declaration===r.full_declaration,"full own header/body "+r.index);
  ck(s.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration,"own full extent "+r.index);
  ck(H.utf8(s.slice(0,r.source_start_utf16)).length===r.source_start_byte&&H.utf8(s.slice(0,r.source_end_utf16)).length===r.source_end_byte,"own byte extent "+r.index);
  ck(eq(H.textPin(r.full_header),r.header_identity)&&eq(H.textPin(r.full_declaration),r.declaration_identity),"own identities "+r.index);
 }
 ck(T.types.length===3&&T.full_driver_utf8===d,"three full driver types");
 for(const t of T.types){
  const x=ds.find(x=>x.name===t.name);
  ck(eq(t.source,I.subject.source)&&t.complete_source_type===x.full_header,"type current source/header "+t.index);
  ck(H.typeFromHeader(x.full_header)===t.complete_imported_type,"full quantified type "+t.index);
  ck(s.slice(t.source_start_utf16,t.source_end_utf16)===x.full_header,"type UTF16 extent "+t.index);
  ck(H.utf8(s.slice(0,t.source_start_utf16)).length===t.source_start_byte&&H.utf8(s.slice(0,t.source_end_utf16)).length===t.source_end_byte,"type UTF8 extent "+t.index);
  ck(d.slice(t.driver_start_utf16,t.driver_end_utf16)===t.complete_imported_example,"full imported example "+t.index);
  ck(eq(H.textPin(t.complete_imported_type),t.type_identity)&&eq(H.textPin(t.complete_imported_example),t.example_identity),"type/example identities "+t.index);
 }
 const audits=r=>Array.from(r.matchAll(/^#print axioms (.+)$/gm),m=>m[1].trim());
 ck(eq(audits(s),audits(d))&&eq(audits(s),T.ordered_axiom_audits)&&eq(audits(s),T.types.map(t=>t.qualified_name)),"all ordered source driver API audits");
 for(const[k,v]of Object.entries(I.docs))pin(JSON.stringify(v,null,2)+"\n",I.document_pins[k],"complete document "+k);
 pin(I.providers.raw,I.providers.pin,"actual214 whole authority");const providers=JSON.parse(I.providers.raw).providers;
 ck(providers.length===214,"actual214 count");
 const C=I.docs.CONTRACTS,L=I.docs.CLOSURE,Q=I.docs.QUALIFICATION,pm=new Map(I.parents.map(p=>[p.record.module,p]));
 ck(C.contracts.length===21&&C.whole_sources.length===11,"project21 contracts11owners");
 for(const w of C.whole_sources){
  pin(w.full_source_utf8,w.source,"whole project owner "+w.module);
  if(pm.has(w.module)){const p=pm.get(w.module).record;ck(eq(w.source,p.source)&&eq(w.current_qualification.API,p.API)&&eq(w.current_qualification.peer,p.peer),"pending project current binding "+w.module);}
  else{const q=w.current_qualification,r=providers[q.provider_index];ck(q.provider_index>=0&&q.path==="providers["+q.provider_index+"]"&&r?.module===w.module,"project exact selector "+w.module);ck(eq(r.source,w.source)&&eq(r.object,q.object)&&eq(q.authority,I.providers.pin),"project exact source/object "+w.module);}
 }
 for(const r of C.contracts){
  const w=C.whole_sources.find(w=>w.module===r.module);ck(!!w&&eq(w.source,r.source),"project owner "+r.index);
  ck(w.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration,"project full body extent "+r.index);
  ck(w.full_source_utf8.slice(r.source_start_utf16,r.source_start_utf16+r.full_header.length)===r.full_header,"project full header extent "+r.index);
  ck(H.utf8(w.full_source_utf8.slice(0,r.source_start_utf16)).length===r.source_start_byte&&H.utf8(w.full_source_utf8.slice(0,r.source_end_utf16)).length===r.source_end_byte,"project byte extent "+r.index);
  ck(eq(H.textPin(r.full_header),r.header_identity)&&eq(H.textPin(r.full_declaration),r.declaration_identity),"project identities "+r.index);
  ck(r.private===false&&["PUBLIC","PUBLIC_IMPORTED","public"].includes(r.visibility)&&!/^\s*private\b/.test(r.full_header),"public imported visibility "+r.index);
 }
 for(const p of I.parents){
  pin(p.source.raw,p.record.source,"parent source "+p.record.module);pin(p.API.raw,p.record.API,"parent API "+p.record.module);pin(p.peer.raw,p.record.peer,"parent peer "+p.record.module);
  const a=JSON.parse(p.API.raw),r=JSON.parse(p.peer.raw);
  ck(eq(a.subject.source,p.record.source)&&eq(a.subject.driver,p.record.driver),"parent API subject "+p.record.module);
  ck(r.status==="CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE"&&r.findings.length===0,"parent closed status "+p.record.module);
  ck(eq(r.subject.source,p.record.source)&&eq(r.subject.driver,p.record.driver)&&eq(r.subject.API,p.record.API),"parent exact peer subject "+p.record.module);
 }
 ck(L.nodes.length===49&&Q.bindings.length===46&&Q.pending.length===2,"46 qualified2pending1own");
 const names=new Set(L.nodes.map(n=>n.module)),order=new Map(L.topological_order.map((n,i)=>[n,i])),edges=[];
 ck(names.size===49&&order.size===49&&L.topological_order.length===49,"unique full topology");
 for(const n of L.nodes){
  pin(n.full_source_utf8,n.source,"whole closure source "+n.module);
  const imports=Array.from(n.full_source_utf8.matchAll(/^import\s+([^\r\n]+)/gm),m=>m[1].trim()).flatMap(x=>x.split(/\s+/));
  ck(eq(imports,n.imports),"literal imports "+n.module);
  for(const i of n.imports)if(names.has(i)){edges.push({from:n.module,to:i});ck(order.get(i)<order.get(n.module),"topology "+n.module+" -> "+i);}else ck(!i.startsWith("P196."),"standard-only external import "+n.module+" -> "+i);
  if(n.module===I.subject.module){ck(eq(n.source,I.subject.source)&&n.full_source_utf8===s&&n.object===null,"own source-only node");continue;}
  if(pm.has(n.module)){const p=pm.get(n.module).record;ck(eq(n.source,p.source)&&eq(n.qualification.API,p.API)&&eq(n.qualification.peer,p.peer)&&n.object===null,"current pending node "+n.module);}
  else{const q=n.qualification,r=providers[q.provider_index],b=Q.bindings.find(b=>b.module===n.module);ck(q.provider_index>=0&&q.path==="providers["+q.provider_index+"]"&&r?.module===n.module,"closure exact selector "+n.module);ck(eq(r.source,n.source)&&eq(r.object,n.object)&&eq(q.authority,I.providers.pin),"closure actual source/object "+n.module);ck(eq(b?.record,r)&&eq(b?.qualification,q),"complete actual row "+n.module);}
 }
 const key=e=>e.from+" -> "+e.to;ck(eq(edges.map(key).sort(),L.edges.map(key).sort()),"all project edges exact");
 const S=I.docs.SDK;ck(S.contracts.length===48&&S.whole_sources.length===9&&S.generated_declaration_bindings.length===20,"SDK48/9/20");
 for(const w of S.whole_sources){pin(w.full_source_utf8,w.source,"whole official owner "+w.module);ck(w.official_url.includes("/v4.19.0/"),"exact SDK release "+w.module);}
 for(const r of S.contracts){
  const w=S.whole_sources.find(w=>eq(w.source,r.source));ck(!!w,"SDK owner "+r.index);
  ck(w.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration,"SDK full declaration "+r.index);
  ck(w.full_source_utf8.slice(r.source_start_utf16,r.source_start_utf16+r.full_header.length)===r.full_header,"SDK header attributes "+r.index);
  ck(eq(H.textPin(r.full_header),r.header_identity)&&eq(H.textPin(r.full_declaration),r.declaration_identity),"SDK identities "+r.index);
 }
 for(const b of S.generated_declaration_bindings){const r=S.contracts[b.contract_index];ck(r?.qualified_name===b.owner&&eq(r.source,b.source)&&r.full_header===b.owner_header,"generated exact owner "+b.name);}
 const R=I.docs.REUSE;ck(R.adapters.length===6&&R.whole_sources.length===1,"six literal pending-source donors");
 for(const w of R.whole_sources)pin(w.full_source_utf8,w.source,"whole private donor owner "+w.module);
 for(const r of R.adapters){const w=R.whole_sources.find(w=>eq(w.source,r.donor_source));ck(eq(r.target_source,I.subject.source),"current donor target source "+r.index);ck(s.slice(r.target_start_utf16,r.target_end_utf16)===r.full_declaration,"target donor extent "+r.index);ck(w.full_source_utf8.slice(r.donor_start_utf16,r.donor_end_utf16)===r.full_declaration,"original donor extent "+r.index);ck(eq(H.textPin(r.full_header),r.header_identity)&&eq(H.textPin(r.full_declaration),r.declaration_identity),"donor identities "+r.index);}
 ck(I.docs.ADDITION.before.source===""&&I.docs.ADDITION.before.driver===""&&I.docs.ADDITION.after.source===s&&I.docs.ADDITION.after.driver===d,"new whole module addition");
 ck(eq(I.docs.SOURCE_PACKET.public_types,T.types)&&I.docs.SOURCE_PACKET.full_source_utf8===s&&I.docs.SOURCE_PACKET.full_driver_utf8===d,"whole source packet");
 ck(I.docs.WORK.execution.source_compiler_invocations===0&&I.docs.WORK.execution.native_invocations===0,"zero compiler/native calls");

 const M=I.measured_correction;
 pin(M.source_inverse.raw,M.source_inverse.pin,"whole measured source and driver inverse");
 pin(M.diagnostic.raw,M.diagnostic.pin,"original immutable Native43 diagnostic");
 pin(M.finding.raw,M.finding.pin,"specification correction disclosure");
 const V=JSON.parse(M.source_inverse.raw),F=JSON.parse(M.finding.raw);
 ck(eq(V.before.source.pin,M.old_source)&&eq(V.before.driver.pin,M.old_driver),"failed exact source/driver identity");
 ck(eq(V.after.source.pin,I.subject.source)&&eq(V.after.driver.pin,I.subject.driver),"fresh exact source/driver identity");
 pin(V.before.source.raw,V.before.source.pin,"complete failed source bytes");
 pin(V.before.driver.raw,V.before.driver.pin,"complete failed driver bytes");
 ck(V.after.source.raw===s&&V.after.driver.raw===d,"complete successor source/driver bytes");
 ck(V.regions.length===2&&V.regions[0].artifact==="source"&&V.regions[1].artifact==="driver","one source region plus one driver region");
 for(const r of V.regions){
  const old=V.before[r.artifact].raw,cur=V.after[r.artifact].raw;
  ck(old.slice(r.offset_utf16,r.offset_utf16+r.before.length)===r.before,"inverse exact old interval "+r.artifact);
  ck(old.slice(0,r.offset_utf16)+r.after+old.slice(r.offset_utf16+r.before.length)===cur,"inverse forward "+r.artifact);
  ck(cur.slice(0,r.offset_utf16)+r.before+cur.slice(r.offset_utf16+r.after.length)===old,"inverse reverse "+r.artifact);
 }
 const oldds=H.contractDeclarations(V.before.source.raw);
 ck(oldds.length===10&&ds.length===10,"ten declarations retained by correction");
 for(let i=0;i<10;i++){
  ck(ds[i].name===oldds[i].name,"correction declaration order "+i);
  ck(ds[i].full_declaration.slice(ds[i].full_header.length)===oldds[i].full_declaration.slice(oldds[i].full_header.length),"all proof/definition bodies literal "+i);
  if(i!==9)ck(ds[i].full_header===oldds[i].full_header,"nine unaffected complete headers "+i);
 }
 const corrected="(FiniteBad ((g j).word 0) ↔ FiniteBad ((f j).word 0))) ∧";
 ck(ds[9].full_header.includes(corrected),"bounded iff parenthesized in complete public header");
 ck(T.types[2].complete_imported_type.includes(corrected),"bounded iff parenthesized in complete imported type");
 ck(s.includes("(∀ j, j ≤ p → ∀ k, (g j).word (k+n) = (f j).word k)")&&V.before.source.raw.includes("(∀ j, j ≤ p → ∀ k, (g j).word (k+n) = (f j).word k)"),"all-exponent hWords clause unchanged");
 ck(eq(audits(V.before.source.raw),audits(s))&&eq(audits(V.before.driver.raw),audits(d)),"all original audit commands literal");
 ck(M.diagnostic.raw.includes(":329:10: error: tactic 'introN' failed, insufficient number of binders"),"exact measured error linkage");
 ck(F.status==="MEASURED_PUBLIC_SPECIFICATION_CORRECTION_SOURCE_ONLY","not mislabeled proof-only or unchanged-type repair");
 ck(V.kind==="MEASURED_PUBLIC_SPECIFICATION_PRECEDENCE_CORRECTION","formal specification correction explicit");
 
 return{schema:"P196_SCALAR_PREFIX_WORD_SHIFT_NATIVE43_SPECIFICATION_SUCCESSOR_CHECKS_V1",status:findings.length?"FINDINGS":"PURE_STATIC_CHECKS_CLOSED",subject:I.subject,comparisons:checks.length,checks,findings,counts:{declarations:10,public_types:3,axiom_audits:3,qualified_parents:46,pending_parents:2,project_contracts:21,SDK_contracts:48,literal_private_donors:6},scope:"Exact complete source/type/provenance/import joins, without Lean execution or mathematical proof qualification.",execution:{source_compiler_invocations:0,imported_driver_invocations:0,native_invocations:0,grid_evaluations:0,original_endpoint_requests:0,ref_mutations:0}};
}
