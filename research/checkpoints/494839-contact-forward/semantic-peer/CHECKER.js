function peerContactForward(I,H) {
 const checks=[]; const eq=(label,a,b)=>checks.push({label,ok:H.equal(a,b)});
 const yes=(label,v)=>eq(label,!!v,true);
 const pin=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const A=I.api,S=I.source,D=I.driver,C=I.contracts.contracts,G=I.closure.modules;
 eq("source identity",H.textPin(S),A.subject.source);
 eq("driver identity",H.textPin(D),A.subject.driver);
 eq("full source in API",A.whole_source_utf8,S);
 eq("full driver in API",A.complete_public_type_driver.text,D);
 eq("three declarations",A.own_declarations.length,3);
 eq("three types",A.public_types.length,3);
 eq("source declaration names",[...S.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(m=>m[1]),A.own_declarations.map(d=>d.name));
 eq("driver example count",[...D.matchAll(/^example\b/gm)].length,3);
 eq("standalone declarations",I.declarations.declarations,A.own_declarations);
 eq("standalone complete types",I.types.types,A.public_types);
 eq("driver complete type binding",A.complete_public_type_driver.types,A.public_types);
 const sourceAudits=[...S.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 const driverAudits=[...D.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 eq("all source audits",sourceAudits,A.ordered_audits);
 eq("all driver audits",driverAudits,A.ordered_audits);
 eq("audit declaration order",sourceAudits,A.own_declarations.map(d=>d.qualified_name));
 for(let i=0;i<3;i++){
  const d=A.own_declarations[i],t=A.public_types[i];
  eq(d.name+" current source",d.source,A.subject.source);
  eq(d.name+" whole declaration extent",S.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);
  eq(d.name+" header identity",H.textPin(d.full_header),d.header_identity);
  eq(d.name+" declaration identity",H.textPin(d.full_declaration),d.declaration_identity);
  eq(d.name+" exact proof boundary",d.full_declaration.slice(0,d.full_declaration.indexOf(" := by")),d.full_header);
  eq(d.name+" complete type",d.full_header.replace("theorem "+d.name,"").trim(),d.full_type);
  eq(d.name+" type source header",t.complete_source_header,d.full_header);
  eq(d.name+" type complete type",t.complete_source_type,d.full_type);
  eq(d.name+" type source pin",t.source,A.subject.source);
  eq(d.name+" type driver pin",t.driver,A.subject.driver);
  eq(d.name+" full driver example extent",D.slice(t.driver_example_start_utf16,t.driver_example_end_utf16),t.complete_imported_example);
  eq(d.name+" example identity",H.textPin(t.complete_imported_example),t.imported_example_identity);
  eq(d.name+" explicit application",t.complete_imported_example,d.full_header.replace("theorem "+d.name,"example")+" := by\n  exact "+d.qualified_name+" "+d.explicit_arguments.join(" "));
 }
 eq("22 defining contracts",C.length,22);
 const graphBy=new Map(G.map(r=>[r.module,r]));
 for(const c of C){
  const src=I.supplierRaws[c.source.git_blob];
  eq(c.qualified_name+" exact defining owner",pin(c.source),pin(graphBy.get(c.module).source));
  eq(c.qualified_name+" full owner source hash",H.textPin(src),pin(c.source));
  eq(c.qualified_name+" complete defining extent",src.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);
  eq(c.qualified_name+" defining header hash",H.textPin(c.full_header),c.header_identity);
  eq(c.qualified_name+" defining body hash",H.textPin(c.full_declaration),c.declaration_identity);
  yes(c.qualified_name+" header starts full body",c.full_declaration.startsWith(c.full_header));
 }
 for(const name of ["original_realizes_step_with_reserve","realizes_downward","coordinateMatch_downward","original_cofinal_contact_candidate"]){
  const c=C.find(c=>c.name===name);
  yes(name+" public original declaration",new RegExp("^theorem "+name+"\\b","m").test(I.supplierRaws[c.source.git_blob]));
 }
 eq("64 whole modules",G.length,64);
 eq("all module names unique",new Set(G.map(r=>r.module)).size,64);
 eq("root exact imports",G.find(r=>r.module===A.subject.module).imports,[...S.matchAll(/^import (.+)$/gm)].map(m=>m[1]));
 const expected=new Map([...I.currentGraph.providers,...I.currentGraph.selected].map(r=>[r.module,r]));
 eq("63 existing dependency identities",expected.size,63);
 for(const r of G){
  if(r.module===A.subject.module){eq("subject closure source",pin(r.source),A.subject.source);yes("subject has no object",!r.object);continue;}
  const e=expected.get(r.module);yes("existing dependency "+r.module,!!e);
  if(!e)continue;
  eq(r.module+" source",pin(r.source),pin(e.source));
  eq(r.module+" imports",r.imports,e.imports);
  if(e.object)eq(r.module+" qualified object",pin(r.object),pin(e.object));
  else yes(r.module+" parent remains without object",!r.object);
 }
 const ord=I.closure.topological_order,seen=new Set(["Std","Lean"]);
 eq("all64 topological entries",ord.length,64);
 for(const name of ord){const r=graphBy.get(name);yes("dependency-first "+name,!!r&&!seen.has(name)&&r.imports.every(n=>seen.has(n)));seen.add(name);}
 const reached=new Set();
 function visit(n){if(["Std","Lean"].includes(n)||reached.has(n))return;const r=graphBy.get(n);if(!r)throw Error(n);reached.add(n);r.imports.forEach(visit);}
 visit(A.subject.module);eq("all64 in actual import cone",reached.size,64);
 eq("49 artifact rows",G.filter(r=>r.object).length,49);
 eq("14 pending parents",G.filter(r=>!r.object&&r.module!==A.subject.module).length,14);
 eq("actual30 adoption pin",A.current_authority.actual_guard30_adoption,I.actual30Adoption);
 eq("current Candidate API",A.current_authority.parent_Candidate_API,I.candidateAPI);
 eq("current Candidate closed peer",A.current_authority.parent_Candidate_peer,I.candidatePeer);
 eq("direct public step source",A.current_authority.physical_step_source,graphBy.get("P196.CarrySwitchOriginalNondepletingTail").source);
 yes("source excludes unchecked proof shortcuts",!/^\s*(?:axiom|unsafe|opaque)\s|\b(?:sorry|admit|native_decide)\b/m.test(S));
 eq("outside Guard31 source scope",I.currentGraph.selected.some(r=>r.module===A.subject.module),false);
 const findings=checks.filter(c=>!c.ok);
 return {schema:"P196_CONTACT_FORWARD_DISTINCT_STATIC_CHECKS_V1",status:findings.length?"FINDINGS":"PASS_SOURCE_TEXT_AND_DATA_ONLY",comparisons:checks.length,findings,checks,execution:{lean:0,source:0,provider:0,driver:0,original_endpoints:0,refs:0}};
}
