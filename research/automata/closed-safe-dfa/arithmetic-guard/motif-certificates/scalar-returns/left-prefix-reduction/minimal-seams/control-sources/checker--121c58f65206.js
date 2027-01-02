function checkMinimal40ParentRebind(I,H){
 const checks=[],findings=[];const ck=(ok,name)=>{checks.push({name,pass:!!ok});if(!ok)findings.push({name});};
 const pin=(raw,p,name)=>ck(H.equal(H.textPin(raw),p),name);
 pin(I.source.raw,I.source.pin,"own source identity");pin(I.driver.raw,I.driver.pin,"own driver identity");
 pin(I.old_API.raw,I.old_API.pin,"historical API identity");
 const A=JSON.parse(I.old_API.raw);
 ck(H.equal(A.subject.source,I.source.pin)&&H.equal(A.subject.driver,I.driver.pin),"own source and driver unchanged");
 ck(A.subject.full_source_utf8===I.source.raw&&A.subject.full_driver_utf8===I.driver.raw,"historical whole subject literal");
 const ds=H.contractDeclarations(I.source.raw);
 ck(ds.length===12&&ds.filter(d=>!d.private).length===3,"complete declaration counts");
 for(const [i,d]of ds.entries()){
  const old=A.own_declarations[i];ck(old.name===d.name&&old.full_header===d.full_header&&old.full_declaration===d.full_declaration,"literal declaration "+i);
 }
 const audits=Array.from(I.source.raw.matchAll(/^#print axioms (.+)$/gm),x=>x[1].trim());
 const da=Array.from(I.driver.raw.matchAll(/^#print axioms (.+)$/gm),x=>x[1].trim());
 ck(H.equal(audits,da)&&H.equal(audits,A.ordered_axiom_audits),"three ordered source/driver/API audits");
 for(const t of A.public_types){
  const d=ds.find(x=>x.name===t.name);
  ck(t.complete_source_type===d.full_header,"type header "+t.index);
  ck(t.complete_imported_type===H.typeFromHeader(d.full_header),"complete type "+t.index);
  ck(I.driver.raw.slice(t.driver_start_utf16,t.driver_end_utf16)===t.complete_imported_example,"driver example "+t.index);
  ck(I.source.raw.slice(t.source_start_utf16,t.source_end_utf16)===d.full_header,"current type extent "+t.index);
  ck(H.utf8(I.source.raw.slice(0,t.source_start_utf16)).length===t.source_start_byte&&H.utf8(I.source.raw.slice(0,t.source_end_utf16)).length===t.source_end_byte,"current type byte extent "+t.index);
 }
 pin(I.providers.raw,I.providers.pin,"actual208 providers whole identity");
 const providers=JSON.parse(I.providers.raw).providers;ck(providers.length===208,"actual208 count");
 const parents=new Map(I.parents.map(p=>[p.record.module,p]));
 for(const P of I.parents){
  const p=P.record;pin(P.source.raw,p.source,"parent source "+p.module);pin(P.API.raw,p.API,"parent API "+p.module);pin(P.peer.raw,p.peer,"parent peer "+p.module);
  const a=JSON.parse(P.API.raw),r=JSON.parse(P.peer.raw);
  ck(H.equal(a.subject.source,p.source)&&H.equal(a.subject.driver,p.driver),"parent complete API subject "+p.module);
  ck(r.status==="CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE"&&r.findings.length===0,"parent distinct closed status "+p.module);
  ck(H.equal(r.subject.source,p.source)&&H.equal(r.subject.driver,p.driver)&&H.equal(r.subject.API,p.API),"parent distinct exact subject "+p.module);
 }
 const C=I.docs.CONTRACTS,L=I.docs.CLOSURE,Q=I.docs.QUALIFICATION;
 ck(C.contracts.length===13&&C.whole_sources.length===8,"project contract counts");
 for(const w of C.whole_sources){
  pin(w.full_source_utf8,w.source,"whole project owner "+w.module);
  if(parents.has(w.module)){
   const p=parents.get(w.module).record;
   ck(H.equal(w.source,p.source)&&H.equal(w.current_qualification.API,p.API)&&H.equal(w.current_qualification.peer,p.peer),"current pending owner "+w.module);
  }else{
   const q=w.current_qualification,r=providers[q.provider_index];
   ck(q.provider_index>=0&&q.path==="providers["+q.provider_index+"]"&&r?.module===w.module,"qualified owner selector "+w.module);
   ck(H.equal(q.authority,I.providers.pin)&&H.equal(r.source,w.source)&&H.equal(q.object,r.object),"qualified owner source/object "+w.module);
  }
 }
 for(const r of C.contracts){
  const w=C.whole_sources.find(w=>w.module===r.module);
  ck(!!w&&H.equal(w.source,r.source),"contract exact owner "+r.index);
  ck(w.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration,"contract complete declaration "+r.index);
  ck(w.full_source_utf8.slice(r.source_start_utf16,r.source_start_utf16+r.full_header.length)===r.full_header,"contract complete header "+r.index);
  ck(H.equal(H.textPin(r.full_header),r.header_identity)&&H.equal(H.textPin(r.full_declaration),r.declaration_identity),"contract exact identities "+r.index);
  const old=I.old_contracts.contracts[r.index];ck(old.full_header===r.full_header,"imported public header unchanged "+r.index);
  if(!parents.has(r.module))ck(old.full_declaration===r.full_declaration&&H.equal(old.source,r.source),"retained qualified declaration "+r.index);
  else ck(H.equal(r.current_qualification.API,parents.get(r.module).record.API)&&H.equal(r.current_qualification.peer,parents.get(r.module).record.peer),"current pending contract joins "+r.index);
 }
 ck(L.nodes.length===47&&Q.bindings.length===44&&Q.pending.length===2,"closure counts44+2+own");
 for(const n of L.nodes){
  pin(n.full_source_utf8,n.source,"closure whole source "+n.module);
  const old=I.old_closure.nodes.find(o=>o.module===n.module);ck(H.equal(old.imports,n.imports),"literal import cone "+n.module);
  if(n.module===A.subject.module){ck(H.equal(n.source,I.source.pin)&&n.full_source_utf8===I.source.raw,"own closure source");continue;}
  if(parents.has(n.module)){
   const p=parents.get(n.module).record;ck(H.equal(n.source,p.source)&&H.equal(n.qualification.API,p.API)&&H.equal(n.qualification.peer,p.peer)&&n.object===null,"closure fresh pending parent "+n.module);
  }else{
   const q=n.qualification,r=providers[q.provider_index],b=Q.bindings.find(b=>b.module===n.module);
   ck(q.provider_index>=0&&r?.module===n.module&&q.path==="providers["+q.provider_index+"]","closure exact actual selector "+n.module);
   ck(H.equal(r.source,n.source)&&H.equal(r.object,n.object)&&H.equal(q.authority,I.providers.pin),"closure retained actual owner "+n.module);
   ck(H.equal(b?.record,r)&&H.equal(b?.qualification,q),"complete qualification row "+n.module);
   ck(old.full_source_utf8===n.full_source_utf8&&H.equal(old.source,n.source)&&H.equal(old.object,n.object),"historical owner scope literal "+n.module);
  }
 }
 ck(H.equal(L.edges,I.old_closure.edges)&&H.equal(L.standard_edges,I.old_closure.standard_edges)&&H.equal(L.topological_order,I.old_closure.topological_order),"literal full graph topology");
 const S=I.SDK;ck(S.contracts.length===41&&S.whole_sources.length===9,"retained complete SDK counts");
 for(const w of S.whole_sources)pin(w.full_source_utf8,w.source,"official whole owner "+w.module);
 for(const r of S.contracts){
  const w=S.whole_sources.find(w=>w.source.git_blob===r.source.git_blob);
  ck(!!w&&w.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration,"SDK declaration extent "+r.index);
  ck(w.full_source_utf8.slice(r.source_start_utf16,r.source_start_utf16+r.full_header.length)===r.full_header,"SDK header extent "+r.index);
  ck(H.equal(H.textPin(r.full_header),r.header_identity)&&H.equal(H.textPin(r.full_declaration),r.declaration_identity),"SDK header/body identity "+r.index);
 }
 for(const b of S.generated_declaration_bindings){
  const r=S.contracts[b.contract_index];ck(r?.qualified_name===b.owner&&H.equal(r.source,b.source)&&r.full_header===b.owner_header,"SDK generated exact owner "+b.name);
 }
 ck(I.docs.WORK.execution.source_compiler_invocations===0&&I.docs.WORK.execution.native_invocations===0,"no source or native execution");
 return{schema:"P196_SCALAR_PREFIX_MINIMAL_NATIVE40_PARENT_REBIND_CHECKS_V1",status:findings.length?"FINDINGS":"PURE_STATIC_CHECKS_CLOSED",subject:{module:A.subject.module,source:I.source.pin,driver:I.driver.pin},comparisons:checks.length,checks,findings,scope:"Exact metadata-only parent successors and actual208 joins; retained whole source review is not replayed.",execution:{source_compiler_invocations:0,imported_driver_invocations:0,native_invocations:0}};
}
