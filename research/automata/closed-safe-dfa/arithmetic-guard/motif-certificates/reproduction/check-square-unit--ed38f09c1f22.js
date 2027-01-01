function checkSquareUnit(I,H,T){
 const R=[],C=(n,ok)=>R.push({name:n,ok:!!ok}),E=H.equal,N=s=>s.replace(/\s+/g,"");
 C("source identity",E(H.textPin(I.source),I.source_pin));C("driver identity",E(H.textPin(I.driver),I.driver_pin));
 C("entry forbidden-token check",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(I.source+I.driver));
 const ds=I.declarations.declarations,ts=I.types.types,pubs=ds.filter(d=>!d.private);
 C("complete public coverage",E(pubs.map(d=>d.qualified_name),ts.map(t=>t.qualified_name)));
 for(const d of ds){C(d.name+" source extent",I.source.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);C(d.name+" source pin",E(d.source,I.source_pin));C(d.name+" full header",d.full_declaration.startsWith(d.full_header)&&E(H.textPin(d.full_header),d.header_identity));C(d.name+" whole declaration",E(H.textPin(d.full_declaration),d.declaration_identity));C(d.name+" byte extents",H.textPin(I.source.slice(0,d.source_start_utf16)).bytes===d.source_start_byte&&H.textPin(I.source.slice(0,d.source_end_utf16)).bytes===d.source_end_byte);}
 for(const t of ts){const d=pubs.find(d=>d.qualified_name===t.qualified_name),ex=I.driver.slice(t.driver_start_utf16,t.driver_end_utf16),a=ex.indexOf(":="),eh=ex.slice(0,a).trim().replace(/^example/,"theorem example_type");C(t.name+" full imported type",T.typeFromHeader(d.full_header)===t.complete_imported_type&&t.complete_source_type===t.complete_imported_type);C(t.name+" driver type",a>0&&N(T.typeFromHeader(eh))===N(t.complete_imported_type));C(t.name+" complete example",ex===t.driver_example&&E(H.textPin(ex),t.driver_example_identity));C(t.name+" full source body",t.full_declaration===d.full_declaration);C(t.name+" type identity",E(H.textPin(t.complete_imported_type),t.type_identity));C(t.name+" source-driver owners",E(t.source,I.source_pin)&&E(t.driver,I.driver_pin));}
 const audit=s=>(s.match(/^#print axioms .+$/gm)||[]).map(x=>{const a=x.slice(14);return a.includes(".")?a:I.module+"."+a;});
 C("source and driver ordered audits",E(audit(I.source),audit(I.driver)));
 C("recorded ordered audits",E(audit(I.driver),I.types.ordered_qualified_audits));
 C("every public theorem audited",E([...pubs.filter(d=>d.kind==="theorem").map(d=>d.qualified_name)].sort(),[...audit(I.driver)].sort()));
 for(const [kind,D,key] of [["project",I.contracts,"whole_suppliers"],["SDK",I.standard,"whole_sources"]]){
  for(const w of D[key])C(kind+" whole "+w.module,E(H.textPin(w.full_source_utf8),w.source));
  for(const r of D.contracts){const w=D[key].find(w=>w.source.git_blob===r.source.git_blob);C(kind+" extent "+r.qualified_name,!!w&&w.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);C(kind+" header "+r.qualified_name,r.full_declaration.startsWith(r.full_header)&&E(H.textPin(r.full_header),r.header_identity));C(kind+" declaration "+r.qualified_name,E(H.textPin(r.full_declaration),r.declaration_identity));C(kind+" byte offsets "+r.qualified_name,H.textPin(w.full_source_utf8.slice(0,r.source_start_utf16)).bytes===r.source_start_byte&&H.textPin(w.full_source_utf8.slice(0,r.source_end_utf16)).bytes===r.source_end_byte);}
 }
 const names=I.closure.nodes.map(n=>n.module);C("distinct graph nodes",names.length===new Set(names).size);C("topological order",E(names,I.closure.topological_order));
 let actual=0,pending=0;
 for(const n of I.closure.nodes){C("whole node "+n.module,E(H.textPin(n.full_source_utf8),n.source));C("direct imports "+n.module,E((n.full_source_utf8.match(/^import .+$/gm)||[]).map(s=>s.slice(7)),n.imports));
  if(n.module===I.module){C("own source-only",E(n.source,I.source_pin)&&n.object===null);continue;}
  const j=I.providers.providers.findIndex(p=>p.module===n.module);
  if(j>=0){actual++;const p=I.providers.providers[j];C("accepted source "+n.module,E(n.source,p.source));C("accepted object "+n.module,E(n.object,p.object));C("accepted row "+n.module,E(n.qualification.path,["providers",j]));}
  else {pending++;C("unqualified parent explicit "+n.module,/(PENDING|HELD|SOURCE_ONLY)/.test(n.status));}
 }
 C("accepted/pending counts",actual===I.closure.counts.qualified_providers&&pending===(I.closure.counts.pending_parents??0)+(I.closure.counts.held_source_only_parents??0));
 for(const e of I.closure.edges)C("dependency order "+e.from+"->"+e.to,names.indexOf(e.to)>=0&&names.indexOf(e.to)<names.indexOf(e.from));
 C("current127 pool",I.providers.providers.length===127);C("current1033 exclusions",I.current.excluded_source_ids.length===1033);C("own source unentered",!I.current.excluded_source_ids.includes(I.source_pin.git_blob));
 if(I.driver_inverse){C("whole driver inverse after",I.driver_inverse.after.whole_utf8===I.driver&&E(I.driver_inverse.after.pin,I.driver_pin));C("whole driver inverse before",E(H.textPin(I.driver_inverse.before.whole_utf8),I.driver_inverse.before.pin));C("source preservation",E(I.driver_inverse.source,I.source_pin));}
 return {schema:"P196_SQUARE_CHAIN_STATIC_REVIEW_CHECKS_V1",module:I.module,status:R.every(r=>r.ok)?"PASS":"FAIL",checks:R,counts:{comparisons:R.length,findings:R.filter(r=>!r.ok).length},execution:{source_invocations:0,type_invocations:0,provider_invocations:0,original_endpoint_requests:0}};
}
