function checkPortNative9Binding(I){
 const W=I.documents,J=k=>JSON.parse(W[k].raw),H=I.textPin,C=[],F=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const ck=(n,b)=>{C.push({name:n,pass:!!b});if(!b)F.push({name:n});};
 for(const[k,w]of Object.entries(W))ck("whole current input "+k,pin(H(w.raw),w.pin));
 const A=J("API"),Old=J("old_API"),D=J("declarations"),T=J("types"),OT=J("old_types"),G=J("closure"),OG=J("old_closure"),P=J("actual121"),R=J("reuse");
 const s=W.source.raw,d=W.driver.raw,au=x=>[...x.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(r=>r[1]);
 ck("source API exact",pin(A.subject.source,W.source.pin)&&A.whole_source_utf8===s);
 ck("driver API exact",pin(A.subject.driver,W.driver.pin)&&pin(A.complete_public_type_driver.source,W.driver.pin)&&A.complete_public_type_driver.whole_utf8===d);
 for(const[k,p]of [["declarations",A.declaration_document],["types",A.public_type_document],["closure",A.complete_source_closure],["reuse",A.literal_accepted_reuse],["inverse",A.source_inverse]])ck("current API "+k,pin(p,W[k].pin));
 ck("same exact contract document",pin(A.contract_document,Old.contract_document));
 ck("same exact SDK document",eq(A.standard_library_reuse,Old.standard_library_reuse));
 ck("same eight full defining contracts",eq(A.direct_defining_contracts,Old.direct_defining_contracts));
 ck("same four whole supplier texts",eq(A.whole_supplier_sources,Old.whole_supplier_sources));
 ck("current complete inverse exposed",pin(A.whole_addition_inverse,W.inverse.pin));
 ck("initial addition explicitly retained",pin(A.initial_whole_addition,Old.whole_addition_inverse));
 ck("all current121 authority fields",Object.keys(A.current_authority).length===Object.keys(I.authority).length&&Object.keys(I.authority).every(k=>pin(A.current_authority[k],I.authority[k])));
 ck("current original9 source/type counts",A.counts.own_declarations===9&&A.counts.public_types===8&&A.counts.ordered_audits===7);
 ck("current whole source declaration rows",D.declarations.length===9);
 const pub=D.declarations.filter(x=>!x.private);
 for(let i=0;i<D.declarations.length;i++){
  const r=D.declarations[i];ck("own declaration slice "+i,s.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
  ck("own declaration header starts "+i,r.full_declaration.startsWith(r.full_header));
  ck("own declaration source "+i,pin(r.source,W.source.pin));
  ck("own declaration body hash "+i,pin(H(r.full_declaration),r.declaration_identity));
  ck("own declaration header hash "+i,pin(H(r.full_header),r.header_identity));
  ck("API complete declaration row "+i,eq(A.own_declarations[i],r));
 }
 ck("eight current full type rows",T.types.length===8&&pub.length===8);
 for(let i=0;i<T.types.length;i++){
  const r=T.types[i],o=OT.types[i],dr=pub[i];
  ck("unchanged full header "+i,r.full_header===o.full_header&&r.full_header===dr.full_header&&r.name===dr.name);
  ck("unchanged complete quantified type "+i,r.full_type===o.full_type);
  ck("unchanged complete example "+i,r.full_imported_example===o.full_imported_example);
  ck("current source extent "+i,s.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration&&r.full_declaration===dr.full_declaration);
  ck("current example extent "+i,d.slice(r.driver_start_utf16,r.driver_end_utf16)===r.full_imported_example);
  ck("current source and driver owners "+i,pin(r.source,W.source.pin)&&pin(r.driver,W.driver.pin));
  ck("complete imported example hash "+i,pin(H(r.full_imported_example),r.example_identity));
  ck("complete API type row "+i,eq(A.public_types[i],r));
 }
 ck("exact source audit order",eq(au(s),A.ordered_audits));
 ck("exact driver audit order",eq(au(d),A.ordered_audits));
 ck("same audit names",eq(A.ordered_audits,Old.ordered_audits)&&eq(A.ordered_audits,T.ordered_qualified_audits));
 ck("whole driver retained in type packet",T.whole_driver_utf8===d);
 ck("graph count preserved",G.nodes.length===14&&G.counts.qualified_providers===13&&G.counts.pending_parents===0&&G.counts.own_pending===1);
 ck("literal graph edges",eq(G.edges,OG.edges));ck("literal graph order",eq(G.topological_order,OG.topological_order));
 ck("literal standard edges",eq(G.standard_edges,OG.standard_edges));ck("literal SDK route",eq(G.standard_SDK,OG.standard_SDK));
 for(const n of G.nodes){
  const o=OG.nodes.find(x=>x.module===n.module);
  ck("literal imports "+n.module,eq(n.imports,o.imports));
  if(n.module===G.root){
   ck("fresh own node source",pin(n.source,W.source.pin)&&n.full_source_utf8===s);
   ck("no invented own object",n.object===null&&/UNCOMPILED/.test(n.status));
  }else{
   ck("literal prior source "+n.module,pin(n.source,o.source)&&n.full_source_utf8===o.full_source_utf8);
   ck("literal prior object "+n.module,pin(n.object,o.object));
   const p=P.providers[n.qualification.provider_index];
   ck("current121 exact provider "+n.module,p?.module===n.module&&pin(p.source,n.source)&&pin(p.object,n.object)&&pin(n.qualification.table,W.actual121.pin));
   ck("complete current provider row "+n.module,eq(n.qualification.complete_provider_row,p));
  }
 }
 ck("literal private donor body",R.identical_whole_declaration===true&&R.donor.full_declaration===R.recipient.full_declaration);
 ck("current private recipient extent",pin(R.recipient.source,W.source.pin)&&s.slice(R.recipient.source_start_utf16,R.recipient.source_end_utf16)===R.donor.full_declaration);
 ck("donor not invented as import",R.compiled_dependency===false&&!G.nodes.some(n=>n.module===R.donor.module));
 ck("old whole review retained",pin(A.independent_review.retained_prior_review,W.prior_peer.pin));
 ck("old API retained",pin(A.independent_review.retained_prior_API,W.old_API.pin));
 ck("new admission not invented",A.current_native9_adoption.status==="PENDING_ROOT_FINAL_ADOPTION_AT_API_SEAL"&&A.current_native9_adoption.authority===null);
 ck("source compiler invocations remain zero",Object.values(A.execution).every(x=>x===0));
 const core=J("core_checks");ck("exact closed core retained",core.status==="PASS"&&core.findings.length===0&&core.comparisons===76);
 return {schema:"P196_FRONTIER_NATIVE9_PORT_REPAIR_BINDING_CHECKS_V1",status:F.length?"FINDINGS":"PASS",comparisons:C.length,findings:F,checks:C,retained_core_comparisons:76,total_comparisons:76+C.length};
}
