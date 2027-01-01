function checkMotifPhase(I) {
 const H=I.textPin,C=[],F=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const ck=(name,pass)=>{C.push({name,pass:!!pass});if(!pass)F.push({name});};
 const im=s=>[...s.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);
 const au=s=>[...s.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(x=>x[1]);
 const {s,d,D,T,K,S,G,A,R,P,X,N,M}=I,sp=H(s),dp=H(d),pub=D.declarations.filter(x=>!x.private);
 ck("source imports",eq(im(s),["P196.OriginalMotifFourObstruction","P196.OriginalModNinePhase"]));
 ck("driver import",eq(im(d),["P196.OriginalMotif196PeriodBound"]));
 ck("17 declarations",D.declarations.length===17);ck("4 public types",pub.length===4&&T.types.length===4);
 ck("source audit order",eq(au(s),pub.map(x=>x.qualified_name)));ck("driver audit order",eq(au(d),au(s)));
 ck("fresh own identity",!X.excluded_source_ids.includes(sp.git_blob));
 for(const r of D.declarations){ck(r.name+" owner",pin(r.source,sp));ck(r.name+" span",s.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);ck(r.name+" header",r.full_declaration.startsWith(r.full_header)&&pin(H(r.full_header),r.header_identity));ck(r.name+" hash",pin(H(r.full_declaration),r.declaration_identity));}
 for(const r of T.types){const o=D.declarations.find(x=>x.name===r.name);ck(r.name+" source type",r.full_header===o?.full_header&&r.full_declaration===o?.full_declaration);ck(r.name+" source",pin(r.source,sp));ck(r.name+" driver",pin(r.driver,dp));ck(r.name+" full example",d.slice(r.driver_start_utf16,r.driver_end_utf16)===r.full_imported_example);ck(r.name+" example hash",pin(H(r.full_imported_example),r.example_identity));ck(r.name+" whole forall",r.full_imported_example.startsWith("example : ∀")&&r.full_imported_example.endsWith("@"+r.qualified_name));ck(r.name+" audit",r.axiom_audit==="#print axioms "+r.qualified_name);}
 ck("explicit phase return",pub.every(r=>r.full_header.includes("(certificateState C i k t).1 = i")));
 ck("no hidden profile/stock premise",pub.every(r=>!/(ActualProfile|GreatestActual|hLow|cycleStockShift|safety_loop)/.test(r.full_header)));
 ck("original n-to-n+1",s.includes("C i k (n + 1) t ht hactual hphase"));
 ck("exact phase multiple law",pub[0].full_header.includes("certificateState C i k (t * j)")&&pub[0].full_header.includes("(certificateState C i 0 t).2 * j"));
 ck("two steps use three phase cycles",s.includes("motif_phase_cycle_states C i 2 t hphase2 3"));
 ck("exact original numeric step",s.includes("value_stepWord _ he.1"));
 ck("full mass true center",s.includes("f.center.toList.sum"));
 for(const [name,v,ws]of [["project",K,K.whole_suppliers],["SDK",S,S.whole_sources]]){
  for(const w of ws)ck(name+" whole "+w.source.git_blob,pin(H(w.full_source_utf8),w.source));
  for(const r of v.contracts){const w=ws.find(x=>x.source.git_blob===r.source.git_blob);ck(r.qualified_name+" "+name+" owner",!!w);ck(r.qualified_name+" "+name+" span",!!w&&w.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);ck(r.qualified_name+" "+name+" header",r.full_declaration.startsWith(r.full_header)&&pin(H(r.full_header),r.header_identity));ck(r.qualified_name+" "+name+" hash",pin(H(r.full_declaration),r.declaration_identity));}
 }
 ck("33 project contracts/11 wholes",K.contracts.length===33&&K.whole_suppliers.length===11);ck("26 SDK contracts/6 wholes",S.contracts.length===26&&S.whole_sources.length===6);
 const by=new Map(P.providers.map((r,i)=>[r.module,{r,i}])),seen=new Set;
 for(const n of G.nodes){ck(n.module+" whole source",pin(H(n.full_source_utf8),n.source));ck(n.module+" literal imports",eq(im(n.full_source_utf8),n.imports));ck(n.module+" unique",!seen.has(n.module));seen.add(n.module);const p=by.get(n.module);if(p){ck(n.module+" current source",pin(n.source,p.r.source));ck(n.module+" current object",pin(n.object,p.r.object));ck(n.module+" original scope",eq(n.imports,p.r.imports));ck(n.module+" table locator",eq(n.qualification.path,["providers",p.i]));}else ck(n.module+" native pending",n.object===null);}
 ck("26 graph modules",G.nodes.length===26);ck("23 qualified",G.nodes.filter(n=>by.has(n.module)).length===23&&G.counts.qualified_project_providers===23);ck("2 pending plus own",G.counts.pending_parent_sources===2&&G.counts.own_uncompiled===1);
 for(const e of G.edges)ck(e.from+" -> "+e.to,G.topological_order.includes(e.to)&&G.topological_order.indexOf(e.to)<G.topological_order.indexOf(e.from));
 ck("own graph source",pin(G.nodes.at(-1).source,sp));
 for(const [m,r]of [["P196.OriginalMotifFourObstruction",N],["P196.OriginalModNinePhase",M]])ck(m+" closed peer",r.findings.length===0&&pin(r.subject.source,G.nodes.find(n=>n.module===m).source));
 ck("whole source addition",A.full_source_utf8===s&&pin(A.subject.source,sp));ck("whole driver addition",A.full_driver_utf8===d&&pin(A.subject.driver,dp));
 ck("source inverse",A.forward.before_source_utf8===""&&A.forward.after_source_utf8===s&&A.inverse.before_source_utf8===s&&A.inverse.after_source_utf8==="");
 ck("driver inverse",A.forward.before_driver_utf8===""&&A.forward.after_driver_utf8===d&&A.inverse.before_driver_utf8===d&&A.inverse.after_driver_utf8==="");
 ck("core exact forward/reverse",A.core_forward.before===A.historical_core.full_source_utf8&&A.core_forward.after===s&&A.core_inverse.before===s&&A.core_inverse.after===A.historical_core.full_source_utf8);
 for(const r of R.rows)ck(r.name+" literal donor",r.donor.full_declaration===r.current.full_declaration&&r.current.full_declaration===D.declarations.find(x=>x.name===r.name)?.full_declaration);
 ck("addition execution zero",Object.values(A.execution).every(x=>x===0));ck("closure execution zero",Object.values(G.execution).every(x=>x===0));
 return {schema:"P196_ORIGINAL_MOTIF_196_PHASE_BOUND_STATIC_CHECKS_V1",status:F.length?"OPEN_FINDINGS":"SOURCE_ONLY_STATIC_PASS",comparisons:C.length,findings:F,checks:C,execution:{native:0,source:0,driver:0,grid:0,original_endpoints:0,refs:0}};
}
