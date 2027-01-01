function verifyFinitePeriodBound(I,H) {
 const checks=[],test=(name,ok)=>checks.push({name,pass:!!ok}),eq=H.equal;
 const peq=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 function raw(p,label){const t=I.rawBySha[p.git_blob];test(label+".identity",typeof t==="string"&&peq(H.textPin(t),p));return t;}
 function doc(name){return JSON.parse(raw(I.documents[name],name));}
 const src=raw(I.documents.source,"source"),drv=raw(I.documents.driver,"driver");
 const D=doc("declarations"),T=doc("types"),C=doc("contracts"),S=doc("standard"),G=doc("closure");
 const Cr=doc("credit"),A=doc("addition"),P=doc("source_packet"),N=doc("annotation_inverse"),M=doc("metadata_inverse");
 const Actual=doc("actual91"),Consumed=doc("current996"),Adoption=doc("adoption");
 const oldSrc=raw(N.source.before,"historical_source"),oldDrv=raw(N.driver.before,"historical_driver");
 test("source.owner",peq(D.source,I.documents.source)&&peq(T.source,I.documents.source)&&peq(P.source,I.documents.source));
 test("driver.owner",peq(T.driver,I.documents.driver)&&peq(P.driver,I.documents.driver)&&T.whole_driver_utf8===drv);
 test("own.counts",D.declarations.length===4&&T.public_types.length===3&&T.ordered_qualified_audits.length===2);
 test("own.import",src.match(/^import .+$/gm).join("\n")==="import P196.CarrySwitchOriginalShortRunObstruction");
 test("own.no_placeholders",!/(^|\n)\s*(sorry|admit|axiom)\b/.test(src));
 test("noncomputable.definition",src.includes("noncomputable def maximalRunLength"));
 test("noncomputable.driver_section",drv.includes("\nnoncomputable section\n")&&drv.endsWith("\nend\n\nend N152CarrySeparation.CarrySwitchOriginalFinitePeriodBoundImportedPublicTypes\n"));
 const ds=new Map(D.declarations.map(d=>[d.name,d]));
 for(const d of D.declarations){
  test("decl."+d.name+".owner",peq(d.source,I.documents.source));
  test("decl."+d.name+".span",src.slice(d.start_utf16,d.end_utf16)===d.complete_declaration);
  test("decl."+d.name+".header",d.complete_declaration.slice(0,d.complete_declaration.indexOf(":=")).trimEnd()===d.complete_header);
  test("decl."+d.name+".hashes",peq(H.textPin(d.complete_header),d.header_identity)&&peq(H.textPin(d.complete_declaration),d.declaration_identity));
  test("decl."+d.name+".visibility",d.private===(d.visibility==="PRIVATE")&&d.complete_declaration.startsWith(d.private?"private theorem ":(d.name==="maximalRunLength"?"noncomputable def ":"theorem ")));
 }
 for(const t of T.public_types){
  const d=ds.get(t.name);
  test("type."+t.name+".source",!!d&&!d.private&&t.complete_header===d.complete_header&&peq(t.source,d.source));
  test("type."+t.name+".span",t.source_start_utf16===d.start_utf16&&t.source_end_utf16===d.end_utf16);
  test("type."+t.name+".example",drv.slice(t.driver_start_utf16,t.driver_end_utf16)===t.full_example&&t.full_example==="example : "+t.complete_type+" :=\n  "+t.qualified_name);
  test("type."+t.name+".driver",peq(t.driver,I.documents.driver)&&peq(H.textPin(t.full_example),t.example_identity));
 }
 const sn=src.match(/^#print axioms (.+)$/gm).map(s=>"N152CarrySeparation.CarrySwitchOriginalFinitePeriodBound."+s.slice(14));
 const dn=drv.match(/^#print axioms (.+)$/gm).map(s=>s.slice(14));
 test("audit.source",eq(sn,T.ordered_qualified_audits));test("audit.driver",eq(dn,T.ordered_qualified_audits));
 for(const side of ["source","driver"]){
  let f=N[side].before_utf8;for(const e of N[side].edits){test("annotation."+side+".one_region."+f.indexOf(e.before),f.split(e.before).length===2);f=f.replace(e.before,e.after);}
  test("annotation."+side+".forward",f===N[side].after_utf8);
  let b=N[side].after_utf8;for(const e of [...N[side].edits].reverse())b=b.replace(e.after,e.before);
  test("annotation."+side+".reverse",b===N[side].before_utf8);
  test("annotation."+side+".before",peq(H.textPin(N[side].before_utf8),N[side].before));
  test("annotation."+side+".after",peq(H.textPin(N[side].after_utf8),N[side].after));
 }
 test("annotation.only_source_change",src===oldSrc.replace("def maximalRunLength","noncomputable def maximalRunLength"));
 test("annotation.proofs_literal",D.declarations.filter(d=>d.name!=="maximalRunLength").every(d=>oldSrc.includes(d.complete_declaration)));
 test("annotation.examples_literal",T.public_types.every(t=>oldDrv.includes(t.full_example)));
 test("metadata.six_documents",M.regions.length===6);
 for(const r of M.regions){test("metadata."+r.name+".before",peq(H.textPin(r.before_utf8),r.before));test("metadata."+r.name+".after",peq(H.textPin(r.after_utf8),r.after));test("metadata."+r.name+".current",peq(r.after,I.documents[r.name]));}
 const hist=JSON.parse(M.regions.find(r=>r.name==="closure").before_utf8);
 test("metadata.parents_literal",eq(hist.modules.slice(0,-1),G.modules.slice(0,-1)));
 test("metadata.edges_literal",eq(hist.edges,G.edges)&&eq(hist.topological_order,G.topological_order));
 test("addition.source",A.before.source_utf8===""&&A.after.source_utf8===src&&peq(A.after.source,I.documents.source));
 test("addition.driver",A.before.driver_utf8===""&&A.after.driver_utf8===drv&&peq(A.after.driver,I.documents.driver));
 const ss=new Map();
 for(const w of C.whole_suppliers){ss.set(w.module,w);test("supplier."+w.module,peq(H.textPin(w.complete_source_utf8),w.source));}
 test("contracts.counts",C.contracts.length===43&&C.whole_suppliers.length===19);
 for(const r of C.contracts){
  const w=ss.get(r.module);test("contract."+r.qualified_name+".owner",!!w&&peq(r.source,w.source));
  test("contract."+r.qualified_name+".span",!!w&&w.complete_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
  test("contract."+r.qualified_name+".header_hashes",r.full_declaration.startsWith(r.full_header)&&peq(H.textPin(r.full_header),r.header_identity)&&peq(H.textPin(r.full_declaration),r.declaration_identity));
 }
 const ar=C.contracts.find(r=>r.qualified_name==="N152CarrySeparation.CarrySwitchMaximalRuns.actualRuns");
 test("actualRuns.noncomputable",ar.full_header.startsWith("noncomputable def actualRuns ")&&eq(N.supplier.source,ar.source)&&N.supplier.complete_header===ar.full_header&&N.supplier.complete_declaration===ar.full_declaration);
 const donor=Cr.donor.complete_declaration,target=Cr.target.complete_declaration;
 let db=donor.slice(donor.indexOf(":= by")+5);for(const e of Cr.proof_body_changes)db=db.replace(e.before,e.after);
 test("credit.two_substitutions",Cr.proof_body_changes.length===2&&db===target.slice(target.indexOf(":= by")+5));
 test("credit.donor",ss.get("P196.CarrySwitchOriginalShortRunObstruction").complete_source_utf8.slice(Cr.donor.start_utf16,Cr.donor.end_utf16)===donor);
 test("credit.target",target===ds.get("finite_dominance_requires_reserve_run").complete_declaration&&peq(Cr.target.source,I.documents.source));
 const std=new Map();
 for(const w of S.whole_sources){std.set(w.source.git_blob,w);test("std."+w.source.git_blob+".whole",peq(H.textPin(w.complete_source_utf8),w.source));}
 test("std.counts_release",S.contracts.length===12&&S.whole_sources.length===4&&S.release==="Lean v4.19.0");
 for(const r of S.contracts){
  const w=std.get(r.source.git_blob);test("std."+r.qualified_name+".span",!!w&&w.complete_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
  test("std."+r.qualified_name+".header",r.full_declaration.startsWith(r.full_header)&&peq(H.textPin(r.full_header),r.header_identity)&&peq(H.textPin(r.full_declaration),r.declaration_identity));
  test("std."+r.qualified_name+".release",r.url===w.url&&r.url.includes("/leanprover/lean4/v4.19.0/src/"));
 }
 test("authority.actual91",Actual.providers.length===91&&G.current_authority.object_count===91);
 test("authority.current996",Consumed.count===996&&Consumed.excluded_source_ids.length===996&&new Set(Consumed.excluded_source_ids).size===996);
 test("authority.four_admissions",Adoption.source_and_type_admissions.length===4&&Adoption.rejected_sources.length===2&&Adoption.provider_count_after_admission===91);
 test("authority.exact",peq(G.current_authority.actual91,I.documents.actual91)&&peq(G.current_authority.current996,I.documents.current996)&&peq(G.current_authority.adoption,I.documents.adoption)&&eq(C.current_authority,G.current_authority));
 const byMod=new Map(G.modules.map(m=>[m.module,m])),top=new Map(G.topological_order.map((x,i)=>[x,i]));
 test("graph.counts",G.modules.length===78&&G.edges.length===114&&G.topological_order.length===78&&byMod.size===78&&top.size===78);
 test("graph.root_last",G.root==="P196.CarrySwitchOriginalFinitePeriodBound"&&G.topological_order[77]===G.root);
 let q=0,p=0;
 for(const m of G.modules){
  test("graph."+m.module+".member",top.has(m.module));
  for(const dep of m.imports||[])if(byMod.has(dep))test("graph."+m.module+".import."+dep,G.edges.some(e=>e.from===m.module&&e.to===dep)&&top.get(dep)<top.get(m.module));
  if(m.original_scope_record){
   q++;const a=Actual.providers[m.provider_index];
   test("provider."+m.module+".scope",a?.module===m.module&&eq(a,m.original_scope_record));
   test("provider."+m.module+".identities",peq(m.source,a.source)&&peq(m.object,a.object));
   test("provider."+m.module+".authority",peq(m.authority,I.documents.actual91));
  }else if(m.module!==G.root){p++;test("pending."+m.module+".fresh",!Consumed.excluded_source_ids.includes(m.source.git_blob));}
 }
 test("graph.exact_partition",q===74&&p===3&&G.counts.qualified_parents===74&&G.counts.pending_parent_sources===3);
 for(const e of G.edges)test("edge."+e.from+"->"+e.to,byMod.has(e.from)&&byMod.has(e.to)&&top.get(e.to)<top.get(e.from));
 for(const p of G.pending_parent_qualifications){
  const r=JSON.parse(raw(p.peer.document,"peer."+p.module)),m=byMod.get(p.module);
  test("peer."+p.module+".status",r.status===p.peer.status);
  test("peer."+p.module+".subject",peq(r.subject.source,p.source)&&peq(r.subject.driver,p.driver)&&peq(r.subject.API,p.API));
  test("peer."+p.module+".node",peq(m.source,p.source)&&peq(m.driver,p.driver)&&peq(m.API,p.API));
 }
 const own=byMod.get(G.root);test("own.graph_identity",peq(own.source,I.documents.source)&&peq(own.driver,I.documents.driver)&&own.native_claim===false);
 test("own.unconsumed",!Consumed.excluded_source_ids.includes(I.documents.source.git_blob));
 test("scope.native2_unchanged",A.existing_native2_sources_unchanged&&P.scope.includes("outside")&&P.execution.compiler===0&&P.execution.source===0&&P.execution.driver===0);
 const failures=checks.filter(x=>!x.pass);
 return {schema:"P196_FINITE_PERIOD_BOUND_STATIC_CHECKS_V1",status:failures.length?"FINDINGS":"PASS_STATIC_ONLY_UNCOMPILED",comparisons:checks.length,findings:failures.length,failures,checks,execution:{Lean:0,native:0,provider:0,search:0,endpoints:0,refs:0}};
}
