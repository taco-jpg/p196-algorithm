export function checkFinitePeriodCertificate(I,H){
 const checks=[];const check=(name,a,b)=>checks.push({name,pass:H.equal(a,b)});const yes=(n,v)=>check(n,!!v,true);
 const pin=(n,s,p)=>check(n,H.textPin(s),p);const J=n=>JSON.parse(I.raw[n]);const norm=s=>s.replace(/\s+/g," ").trim();
 for(const n of Object.keys(I.raw))pin("input."+n,I.raw[n],I.pins[n]);
 const D=J("declarations"),T=J("types"),C=J("contracts"),S=J("std_contracts"),G=J("closure"),V=J("addition_inverse"),P=J("preventive_inverse"),W=J("work"),Q=J("actual77"),U=J("current980"),src=I.raw.source,drv=I.raw.driver;
 const subject=D.subject,ns=subject.namespace,owners=new Map(Q.providers.map((r,i)=>[r.module,{r,i}]));
 check("subject.source",subject.source,I.pins.source);check("subject.driver",subject.driver,I.pins.driver);check("subject.types",T.subject,subject);check("subject.work",W.subject,subject);
 check("counts.declarations",D.counts,{all:2,public:2,private:0});check("counts.types",T.counts,{public_types:2,ordered_audits:2});
 check("names",D.declarations.map(x=>x.name),["actual_period_dominance_iff_nonnegative","actual_dominating_period_nondepleting_tail"]);
 check("lexical.names",[...src.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(x=>x[1]),D.declarations.map(x=>x.name));
 yes("no_private_copy",!/^private /m.test(src));yes("no_unproved_command",!/\b(sorry|admit|axiom|native_decide)\b/.test(src.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
 check("types.whole_driver",T.full_driver_utf8,drv);yes("types.scope",drv.startsWith(T.lexical_scope));
 for(const [i,d]of D.declarations.entries()){
  const t=T.public_types[i],p="own."+i;
  check(p+".source",d.source,I.pins.source);check(p+".extent",src.slice(d.start_utf16,d.end_utf16),d.complete_declaration);
  pin(p+".body",d.complete_declaration,d.declaration_identity);pin(p+".header",d.complete_header,d.header_identity);yes(p+".header_prefix",d.complete_declaration.startsWith(d.complete_header));
  check(p+".name",d.qualified_name,ns+"."+d.name);check(p+".public",d.visibility,"public");check(p+".private",d.private,false);
  check(p+".type_header",t.complete_header,d.complete_header);check(p+".type_source",t.source,I.pins.source);check(p+".type_driver",t.driver,I.pins.driver);
  check(p+".type_start",t.source_start_utf16,d.start_utf16);check(p+".type_end",t.source_end_utf16,d.end_utf16);check(p+".type_pin",t.header_identity,d.header_identity);
  const ft=d.complete_header.slice(("theorem "+d.name).length).trimStart();check(p+".full_type",t.full_type,ft);check(p+".complete_type",t.complete_type,ft);
  check(p+".example_extent",drv.slice(t.driver_start_utf16,t.driver_end_utf16),t.full_example);check(p+".example_alias",t.full_imported_example,t.full_example);pin(p+".example_pin",t.full_example,t.example_identity);
  check(p+".example_full_type",norm(t.full_example.slice(0,t.full_example.indexOf(":=")).replace(/^example\s*/,"")),norm(ft));yes(p+".qualified_application",t.full_example.slice(t.full_example.indexOf(":=")+2).includes(t.qualified_name));
  for(const [label,term]of [["actual","(hc : ActualProfile q L threshold c)"],["positive","(hp : 0<p)"],["return","iterate profileSuccessor p c=c"],["reserve","Realizes q L threshold c (2*p+3) n"],["finite","(stockLengths (markedPattern c.1.1 c.2) (actualRuns q L n)).length"]])yes(p+".premise."+label,d.complete_header.includes(term));
 }
 check("audits.source",[...src.matchAll(/^#print axioms ([^\r\n]+)$/gm)].map(x=>ns+"."+x[1]),T.ordered_audits);
 check("audits.driver",[...drv.matchAll(/^#print axioms ([^\r\n]+)$/gm)].map(x=>x[1]),T.ordered_audits);check("audits.order",T.ordered_audits,D.declarations.map(x=>x.qualified_name));
 check("contract.count",C.count,21);check("contract.rows",C.contracts.length,21);check("contract.wholes",C.whole_suppliers.length,13);
 const wholes=new Map(C.whole_suppliers.map(w=>[w.module,w]));
 for(const [i,w]of C.whole_suppliers.entries()){const o=owners.get(w.module);yes("whole."+i+".owner",!!o);pin("whole."+i+".source",w.complete_source_utf8,w.source);check("whole."+i+".original",w.source,o?.r.source);check("whole."+i+".qualification",w.qualification,{document:I.pins.actual77,path:["providers",o?.i]});}
 for(const [i,c]of C.contracts.entries()){const w=wholes.get(c.module),o=owners.get(c.module),p="contract."+i;yes(p+".whole",!!w);check(p+".source",c.source,w?.source);check(p+".extent",w?.complete_source_utf8.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);pin(p+".body",c.full_declaration,c.declaration_identity);pin(p+".header",c.full_header,c.header_identity);yes(p+".prefix",c.full_declaration.startsWith(c.full_header));check(p+".name",c.qualified_name,c.namespace+"."+c.name);check(p+".qualification",c.current_qualification,{document:I.pins.actual77,path:["providers",o?.i]});}
 check("std.release",S.release,"Lean 4.19.0");check("std.contracts",S.contracts.length,3);check("std.wholes",S.whole_sources.length,2);
 const sw=new Map(S.whole_sources.map(w=>[w.source.git_blob,w]));
 for(const [i,w]of S.whole_sources.entries()){pin("std.whole."+i,w.complete_source_utf8,w.source);yes("std.url."+i,w.url.startsWith("https://raw.githubusercontent.com/leanprover/lean4/v4.19.0/src/"));}
 for(const [i,c]of S.contracts.entries()){const w=sw.get(c.source.git_blob);check("std.contract."+i+".source",c.source,w?.source);check("std.contract."+i+".url",c.url,w?.url);check("std.contract."+i+".extent",w?.complete_source_utf8.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);pin("std.contract."+i+".body",c.full_declaration,c.declaration_identity);yes("std.contract."+i+".header",c.full_declaration.startsWith(c.full_header));}
 for(const [field,name]of [["actual77","actual77"],["adoption","adoption37"],["current980","current980"]])check("authority."+field,G.current_authority[field],I.pins[name]);
 check("authority.contracts",C.current_authority,G.current_authority);check("authority.providers",Q.providers.length,77);check("authority.consumed",U.excluded_source_ids.length,980);yes("own.fresh",!U.excluded_source_ids.includes(I.pins.source.git_blob));
 check("graph.counts",G.counts,{modules:72,qualified_parents:71,pending_parent_sources:0,own_uncompiled:1,edges:103});check("graph.root",G.root,subject.module);check("graph.order",G.topological_order,G.modules.map(x=>x.module));check("graph.unique",new Set(G.topological_order).size,G.modules.length);
 const order=new Map(G.topological_order.map((m,i)=>[m,i]));
 for(const [i,r]of G.modules.entries()){const o=owners.get(r.module),p="module."+i;if(r.module===G.root){check(p+".source",r.source,I.pins.source);check(p+".imports",r.imports,[...src.matchAll(/^import ([^\r\n]+)/gm)].map(x=>x[1]));check(p+".status",r.status,"OWN_SOURCE_AND_DRIVER_NATIVE_PENDING");check(p+".native",r.native_claim,false);}else{yes(p+".owner",!!o);check(p+".source",r.source,o?.r.source);check(p+".object",r.object,o?.r.object);check(p+".imports",r.imports,o?.r.imports);check(p+".scope",r.original_scope_record,o?.r);check(p+".qualification",r.qualification,{document:I.pins.actual77,path:["providers",o?.i]});check(p+".status",r.status,"QUALIFIED_ORIGINAL_PROVIDER_EXACT_SCOPE_REUSED");}for(const dep of r.imports)if(dep!=="Std")yes(p+".dependency."+dep,order.has(dep)&&order.get(dep)<order.get(r.module));}
 check("graph.edges",G.edges,G.modules.flatMap(r=>r.imports.filter(x=>x!=="Std").map(to=>({from:r.module,to}))));check("graph.standard",G.standard_imports,["Std"]);
 check("addition.subject",V.subject,subject);check("addition.edits",V.existing_project_source_edits,0);check("addition.definitions",V.existing_definitions_modified,0);check("addition.roles",V.documents.map(x=>x.role),["source","driver"]);
 for(const r of V.documents){pin("addition."+r.role+".before",r.before,r.before_pin);pin("addition."+r.role+".after",r.after,r.after_pin);check("addition."+r.role+".empty",r.before,"");check("addition."+r.role+".current",r.after,I.raw[r.role]);}
 pin("correction.before",P.before.whole_utf8,P.before.pin);pin("correction.after",P.after.whole_utf8,P.after.pin);check("correction.current",P.after.whole_utf8,src);
 let fw=P.before.whole_utf8;for(const r of P.regions){check("correction.unique",fw.split(r.before).length,2);fw=fw.replace(r.before,r.after);}check("correction.forward",fw,src);let bw=src;for(const r of [...P.regions].reverse())bw=bw.replace(r.after,r.before);check("correction.reverse",bw,P.before.whole_utf8);
 for(const d of D.declarations){const at=P.before.whole_utf8.indexOf("theorem "+d.name);check("correction.header."+d.name,P.before.whole_utf8.slice(at,at+d.complete_header.length),d.complete_header);}
 yes("reuse.forward",D.declarations[0].complete_declaration.includes("supplied_reserve_forward_window q L threshold ha c 3 p n"));yes("reuse.affine",D.declarations[0].complete_declaration.includes("actual_supplied_window_stock_phases"));yes("default.nonnegative",D.declarations[0].complete_declaration.includes("exact Int.ofNat_nonneg _"));yes("reuse.tail",D.declarations[1].complete_declaration.includes("actual_supplied_nondepleting_tail"));
 check("work.private_copies",W.private_adapter_copies,0);check("work.execution",Object.values(W.execution).reduce((n,x)=>n+x,0),0);
 return {schema:"P196_FINITE_PERIOD_CERTIFICATE_STATIC_CHECKS_V1",status:checks.every(x=>x.pass)?"ALL_STATIC_CHECKS_PASS":"FINDINGS",subject,comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,execution:{Lean:0,source:0,driver:0,provider:0,native:0,original_endpoints:0,refs:0}};
}