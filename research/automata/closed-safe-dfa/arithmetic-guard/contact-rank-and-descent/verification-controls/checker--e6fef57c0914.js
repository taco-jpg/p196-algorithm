function checkContactCandidate(I,H) {
 const checks=[];const eq=(a,b)=>H.equal(a,b);const add=(name,pass)=>checks.push({name,pass:!!pass});
 add("whole source identity",eq(H.textPin(I.source),I.sourcePin));
 add("whole driver identity",eq(H.textPin(I.driver),I.driverPin));
 add("eighteen declarations",I.declarations.length===18);
 add("sixteen public declarations",I.declarations.filter(d=>d.visibility==="public").length===16);
 add("two private adapters",I.declarations.filter(d=>d.visibility==="private").length===2);
 for(const d of I.declarations){
  add(d.name+" full source span",I.source.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  add(d.name+" exact header prefix",d.full_declaration.startsWith(d.full_header+(d.definition_form==="equations"?"\n  |":" :=")));
  add(d.name+" complete declaration hash",eq(H.textPin(d.full_declaration),d.declaration_identity));
  add(d.name+" complete header hash",eq(H.textPin(d.full_header),d.header_identity));
  add(d.name+" current source",eq(d.source,I.sourcePin));
 }
 add("sixteen full public types",I.types.length===16);
 for(const t of I.types){
  const d=I.declarations.find(d=>d.name===t.declaration_name);
  const ex=d.full_header.replace(/^(?:noncomputable )?(?:def|theorem) [A-Za-z0-9_]+/,"example")+" := by\n  exact "+d.qualified_name+(d.explicit_arguments.length?" "+d.explicit_arguments.join(" "):"");
  add(t.declaration_name+" whole imported example",ex===t.complete_imported_example);
  add(t.declaration_name+" driver example span",I.driver.slice(t.driver_example_start_utf16,t.driver_example_end_utf16)===ex);
  add(t.declaration_name+" example hash",eq(H.textPin(ex),t.imported_example_identity));
  add(t.declaration_name+" full source type",t.complete_source_header===d.full_header&&t.complete_source_type===d.full_type);
  add(t.declaration_name+" exact source and driver",eq(t.source,I.sourcePin)&&eq(t.driver,I.driverPin));
 }
 add("own namespace opened by driver",I.driver.includes("open N152CarrySeparation.CarrySwitchOriginalContactCandidate\n"));
 const srcAudits=[...I.source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
 const drvAudits=[...I.driver.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
 add("seven exact ordered source audits",I.audits.length===7&&eq(srcAudits,I.audits));
 add("same driver audit order",eq(drvAudits,I.audits));
 add("no bypass token",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(I.source));
 add("no generic extraction reproof/call",!I.source.includes("live_vector_profile"));
 add("literal inherited private geometry adapter",I.declarations.find(d=>d.name==="realizes_fits").full_declaration===I.parentDeclarations.find(d=>d.name==="realizes_fits").full_declaration);
 add("rank bound uses accepted monotonicity",I.declarations.find(d=>d.name==="stock_refinement_rank_le").full_declaration.includes("exact infiniteRank_mono"));
 const actual=I.declarations.find(d=>d.name==="cofinal_contact_candidate").full_declaration;
 add("actual profile obtained from original stratum",actual.includes("cofinal_contact_stratum q L threshold")&&actual.includes("have hActual"));
 add("same endpoint in actual realization",actual.includes("contactCandidate c r profile) K (n+t)"));
 const final=I.declarations.find(d=>d.name==="original_cofinal_contact_candidate").full_header;
 add("original admissibility retained",final.includes("(ha : FoldedDecimal.Admissible L q)"));
 add("original bounded support retained",final.includes("(hLow : ∀ u, threshold≤u →"));
 add("no desired candidate premise",!final.slice(0,final.indexOf(":\n    ∃ g")).includes("contactCandidate"));
 add("full witness and stock matches retained",final.includes("ContactWindow q L threshold c p i0 g r i v H Q n t")&&final.includes("contactStocks q L c r (n+t)"));
 const by=new Map(I.closure.modules.map(r=>[r.module,r]));
 const order=new Map(I.closure.topological_order.map((n,i)=>[n,i]));
 add("63 unique modules",by.size===63&&I.closure.modules.length===63&&order.size===63);
 add("47 prior artifacts",I.closure.modules.filter(r=>r.object).length===47);
 add("15 pending parents and own",I.closure.modules.filter(r=>!r.object).length===16);
 add("correct root",I.closure.root==="P196.CarrySwitchOriginalContactCandidate");
 for(const r of I.closure.modules){
  add(r.module+" dependency order",(r.imports||[]).every(n=>!by.has(n)||order.get(n)<order.get(r.module)));
  if(r.object){
   const p=I.providers.providers.find(p=>p.module===r.module);
   add(r.module+" exact original source/object",!!p&&eq(p.source,r.source)&&eq(p.object,r.object));
   add(r.module+" exact imports",!!p&&eq(p.imports,r.imports));
  }
 }
 add("own direct parent only",eq(by.get(I.closure.root).imports,["P196.CarrySwitchOriginalContactStratum"]));
 add("current rank repair pending",by.get("P196.CarrySwitchOriginalProfileSuccessor").source.git_blob==="f4b1596b17e2677983caaaed175a114ad6d71314"&&by.get("P196.CarrySwitchOriginalProfileSuccessor").object===null);
 add("41 complete supplier contracts",I.contracts.contracts.length===41);
 for(const c of I.contracts.contracts){
  add(c.qualified_name+" exact owner",eq(by.get(c.module).source,c.source));
  add(c.qualified_name+" header hash",eq(H.textPin(c.full_header),c.header_identity));
  add(c.qualified_name+" defining hash",eq(H.textPin(c.full_declaration),c.declaration_identity));
  const inherited=I.parentContracts.find(x=>x.qualified_name===c.qualified_name);
  const own=I.parentDeclarations.find(x=>x.qualified_name===c.qualified_name);
  if(inherited)add(c.qualified_name+" literal inherited full contract",eq(inherited,c));
  else if(own)add(c.qualified_name+" literal parent declaration",eq(own,c));
  else add(c.qualified_name+" full source extent",I.newSupplierSources[c.source.git_blob].slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
 }
 add("complete source addition",I.addition.source.before===""&&I.addition.source.after===I.source);
 add("complete driver addition",I.addition.driver.before===""&&I.addition.driver.after===I.driver);
 return{schema:"P196_CONTACT_CANDIDATE_STATIC_CHECKS_V1",status:checks.every(c=>c.pass)?"PASS":"FINDINGS",comparisons:checks.length,findings:checks.filter(c=>!c.pass),checks,execution:{static_javascript_only:true,lean:0,providers:0,types:0,endpoints:0,refs:0}};
}
