function reviewCurrentMotifDelivery(input,H){
 const checks=[],D={},eq=(a,b)=>H.equal(a,b),t=(n,p)=>checks.push({name:n,pass:!!p}),P=k=>input.documents[k].pin,R=k=>input.documents[k].raw;
 const rawKeys=new Set(["current_source","motif_driver","insertion_source","insertion_driver"]);
 for(const[k,r]of Object.entries(input.documents)){t("input."+k,eq(H.textPin(r.raw),r.pin));if(!rawKeys.has(k))D[k]=JSON.parse(r.raw);}
 const specs=[
 {l:"motif",s:"current_source",d:"motif_driver",a:"current_api",dec:"current_decls",typ:"current_types",old:"motif_types",cl:"current_closure",add:"current_addition",n:16,p:9,v:7,aud:4},
 {l:"insertion",s:"insertion_source",d:"insertion_driver",a:"current_insertion_api",dec:"insertion_decls",typ:"insertion_types",old:"insertion_types",cl:"current_insertion_closure",add:"current_insertion_addition",n:8,p:7,v:1,aud:3}];
 for(const x of specs){
  const a=D[x.a],s=R(x.s),d=R(x.d),ds=D[x.dec].declarations,ts=D[x.typ].types,pub=ds.filter(r=>!r.private),cl=D[x.cl];
  t(x.l+".source",eq(a.subject.source,P(x.s))&&a.subject.full_source_utf8===s);
  t(x.l+".driver",eq(a.subject.driver,P(x.d))&&a.subject.full_driver_utf8===d);
  t(x.l+".module",a.subject.module==="P196.OriginalMotif"+(x.l==="motif"?"Certificate":"Insertion"));
  t(x.l+".declaration-reference",eq(a.complete_declarations.document,P(x.dec))&&eq(a.complete_declarations.path,["declarations"]));
  t(x.l+".type-reference",eq(a.full_type_packet,P(x.typ))&&eq(a.public_types,ts));
  t(x.l+".closure-addition-supplier",eq(a.dependency_closure,P(x.cl))&&eq(a.whole_addition,P(x.add))&&eq(a.current_suppliers,P("current_suppliers")));
  t(x.l+".counts",ds.length===x.n&&pub.length===x.p&&ts.length===x.p&&ds.length-pub.length===x.v&&a.counts.declarations===x.n&&a.counts.public_types===x.p&&a.counts.private_helpers===x.v&&a.counts.named_audits===x.aud);
  t(x.l+".uncompiled",a.native_invocations===0&&a.source_compiler_invocations===0&&a.imported_driver_invocations===0&&a.original_endpoint_requests===0);
  for(const[i,r]of ds.entries()){
   t(x.l+".decl-owner."+i,r.index===i&&eq(r.source,P(x.s))&&r.qualified_name===r.namespace+"."+r.name);
   t(x.l+".decl-extent."+i,s.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration&&r.full_declaration.startsWith(r.full_header));
   t(x.l+".decl-identities."+i,eq(H.textPin(r.full_header),r.header_identity)&&eq(H.textPin(r.full_declaration),r.declaration_identity));
   t(x.l+".decl-visibility."+i,r.private===(r.visibility==="private"));
  }
  for(const[i,r]of ts.entries()){
   const q=pub[i],old=D[x.old].types[i];
   t(x.l+".type-owner."+i,r.index===i&&r.qualified_name===q.qualified_name&&r.source_declaration_name===q.name&&eq(r.source,P(x.s))&&eq(r.driver,P(x.d)));
   t(x.l+".type-header-extent."+i,r.complete_header===q.full_header&&r.source_start_utf16===q.source_start_utf16&&r.source_end_utf16===q.source_end_utf16);
   t(x.l+".type-example."+i,d.slice(r.driver_start_utf16,r.driver_end_utf16)===r.full_example&&eq(H.textPin(r.full_example),r.example_identity));
   t(x.l+".type-preserved."+i,r.complete_header===old.complete_header&&r.full_type===old.full_type&&r.complete_type===old.complete_type&&r.full_example===old.full_example);
  }
  const sa=[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>a.subject.module+"."+m[1]),da=[...d.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
  t(x.l+".ordered-audits",da.length===x.aud&&eq(da,a.ordered_axiom_audits)&&eq(da,D[x.typ].ordered_audits)&&eq(da,sa));
  t(x.l+".whole-driver",D[x.typ].full_driver_utf8===d);
  for(const k of["source","driver"]){const row=D[x.add][k];t(x.l+".whole-addition."+k,eq(row.pin,P(k==="source"?x.s:x.d))&&row.before_utf8===""&&row.after_utf8===(k==="source"?s:d));}
  const mods=new Map(cl.modules.map(r=>[r.module,r])),order=cl.topological_order;
  t(x.l+".closure-root",cl.root===a.subject.module&&order.at(-1)===a.subject.module);
  t(x.l+".closure-cardinality",mods.size===cl.modules.length&&mods.size===a.counts.closure_modules&&order.length===mods.size&&new Set(order).size===mods.size);
  for(const[i,m]of cl.modules.entries()){
   t(x.l+".closure-bytes."+i,eq(H.textPin(m.full_source_utf8),m.source));
   t(x.l+".closure-imports."+i,eq([...m.full_source_utf8.matchAll(/^import\s+([^\n\r]+)/gm)].flatMap(z=>z[1].trim().split(/\s+/)),m.imports));
   if(m.module==="P196.OriginalMotifCertificate")t(x.l+".motif-owner."+i,eq(m.source,P("current_source"))&&m.full_source_utf8===R("current_source"));
   else if(m.module==="P196.OriginalMotifInsertion")t(x.l+".insertion-owner."+i,eq(m.source,P("insertion_source"))&&m.full_source_utf8===R("insertion_source"));
   else{const q=D.current_suppliers.rows.find(r=>r.module===m.module);t(x.l+".qualified-owner."+i,!!q&&eq(m.source,q.source)&&eq(m.object,q.object));}
  }
  const sort=a=>a.map(r=>r.from+" -> "+r.to).sort(),edges=cl.modules.flatMap(r=>r.imports.filter(n=>mods.has(n)).map(n=>({from:r.module,to:n})));
  t(x.l+".exact-edges",eq(sort(edges),sort(cl.edges)));
  t(x.l+".dependency-order",cl.edges.every(r=>order.indexOf(r.to)<order.indexOf(r.from)));
  t(x.l+".current-context",eq(a.current_evidence.current1004,P("current1004"))&&eq(a.current_evidence.native3_adoption,P("actual98"))&&eq(a.current_evidence.old_five_root_readback,P("old5_readback")));
 }
 t("motif-44-contracts",eq(D.current_api.used_defining_contracts.document,P("contracts"))&&D.contracts.contracts.length===44);
 t("motif-source-inverse",eq(D.current_api.whole_source_inverse,P("correction_inverse"))&&eq(D.current_decls.source_successor_inverse,P("correction_inverse"))&&eq(D.current_types.source_successor_inverse,P("correction_inverse")));
 t("insertion-parent",eq(D.current_insertion_api.parent_API,P("current_api"))&&eq(D.current_insertion_api.parent_source_inverse,P("correction_inverse")));
 const ic=D.current_insertion_contracts,mods=new Map(D.current_insertion_closure.modules.map(r=>[r.module,r]));
 t("insertion-seven-contracts",ic.contracts.length===7&&eq(ic.parent_source,P("current_source"))&&eq(ic.own_source,P("insertion_source"))&&eq(D.current_insertion_api.used_defining_contracts.document,P("current_insertion_contracts")));
 for(const[i,c]of ic.contracts.entries()){
  const m=mods.get(c.module);t("insertion-contract-owner."+i,!!m&&eq(c.source,m.source));
  t("insertion-contract-extent."+i,m.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration&&c.full_declaration.startsWith(c.full_header));
  t("insertion-contract-identities."+i,eq(H.textPin(c.full_header),c.header_identity)&&eq(H.textPin(c.full_declaration),c.declaration_identity));
 }
 const S=D.current_suppliers;
 t("twelve-qualified",S.rows.length===12&&S.counts.qualified_parents===12&&S.counts.in_current98===7&&S.counts.earlier_original_scopes_with_Root_complete_binary_readback===5);
 for(const[i,r]of S.rows.entries()){
  const prior=D.suppliers.rows.find(x=>x.module===r.module);
  t("original-provider-fields."+i,!!prior&&eq(prior.source,r.source)&&eq(prior.object,r.object)&&eq(prior.original_scope,r.original_scope)&&r.scope_preserved===true&&eq(r.historical_current_qualification,prior.current_qualification));
  const loc=r.current_qualification.document?r.current_qualification:r.current_qualification.retained,tab=loc.document.git_blob===P("actual98").git_blob?D.actual98:D.old5_readback,row=loc.path.reduce((v,k)=>v[k],tab);
  t("current-provider-locator."+i,loc.path.every(k=>typeof k!=="number"||k>=0)&&row.module===r.module&&eq(row.source,r.source)&&eq(row.object??row.pin,r.object));
 }
 t("unconsumed-subject-identities",D.current1004.count===1004&&D.current1004.excluded_source_ids.length===1004&&!D.current1004.excluded_source_ids.includes(P("current_source").git_blob)&&!D.current1004.excluded_source_ids.includes(P("insertion_source").git_blob));
 t("actual98-to-adoption",eq(D.actual98.adoption,P("native3_adoption"))&&eq(D.current1004.native3_adoption,P("native3_adoption")));
 return{schema:"P196_CURRENT_MOTIF_PAIR_DELIVERY_PEER_CHECKS_V1",comparisons:checks.length,findings:checks.filter(r=>!r.pass),checks,source_invocations:0,native_invocations:0,original_endpoint_requests:0};
}
