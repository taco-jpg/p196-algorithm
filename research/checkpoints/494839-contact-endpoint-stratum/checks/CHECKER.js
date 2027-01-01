function checkContactStratum(I,H) {
  const checks=[]; const eq=(a,b)=>H.equal(a,b);
  const add=(name,ok)=>checks.push({name,pass:!!ok});
  const norm=s=>s.replace(/\s+/g,"");
  add("source complete identity",eq(H.textPin(I.source),I.sourcePin));
  add("driver complete identity",eq(H.textPin(I.driver),I.driverPin));
  add("eleven complete declarations",I.declarations.length===11);
  add("six public declarations",I.declarations.filter(d=>d.visibility==="public").length===6);
  add("five private adapters",I.declarations.filter(d=>d.visibility==="private").length===5);
  for(const d of I.declarations){
    add(d.name+" source span",I.source.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
    add(d.name+" header prefix",d.full_declaration.startsWith(d.full_header+" :="));
    add(d.name+" header identity",eq(H.textPin(d.full_header),d.header_identity));
    add(d.name+" declaration identity",eq(H.textPin(d.full_declaration),d.declaration_identity));
    add(d.name+" source binding",eq(d.source,I.sourcePin));
  }
  add("six complete imported types",I.types.length===6);
  for(const t of I.types){
    const d=I.declarations.find(d=>d.name===t.declaration_name);
    const example=d.full_header.replace(/^(?:noncomputable )?(?:def|theorem) [A-Za-z0-9_]+/,"example")+" := by\n  exact "+d.qualified_name+" "+d.explicit_arguments.join(" ");
    add(t.declaration_name+" full header",t.complete_source_header===d.full_header);
    add(t.declaration_name+" full type",t.complete_source_type===d.full_type);
    add(t.declaration_name+" full example",t.complete_imported_example===example);
    add(t.declaration_name+" driver span",I.driver.slice(t.driver_example_start_utf16,t.driver_example_end_utf16)===t.complete_imported_example);
    add(t.declaration_name+" example hash",eq(H.textPin(t.complete_imported_example),t.imported_example_identity));
    add(t.declaration_name+" source and driver identities",eq(t.source,I.sourcePin)&&eq(t.driver,I.driverPin));
  }
  const sourceAudits=[...I.source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  const driverAudits=[...I.driver.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  add("three exact ordered source audits",sourceAudits.length===3&&eq(sourceAudits,I.audits));
  add("same three driver audits",eq(driverAudits,I.audits));
  add("single inherited vector extraction call",(I.source.match(/\blive_vector_profile\b/g)||[]).length===1);
  add("no forbidden proof token",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(I.source));
  const adapter=I.declarations.find(d=>d.name==="realizes_fits");
  add("literal current private adapter",adapter.full_declaration===I.parentAPI.own_declarations.find(d=>d.name==="realizes_fits").full_declaration);
  const window=I.declarations.find(d=>d.name==="ContactWindow");
  const parent=I.parentAPI.own_declarations.find(d=>d.name==="original_cofinal_finite_contact_approaches");
  add("complete original witness tail",norm(window.full_declaration.slice(window.full_declaration.indexOf(":=")+2))===norm(parent.full_header.slice(parent.full_header.indexOf("Q<t/p"))));
  add("admissibility and support premises retained",I.declarations.find(d=>d.name==="original_cofinal_contact_stratum").full_header.includes("(ha : FoldedDecimal.Admissible L q)")&&I.declarations.find(d=>d.name==="original_cofinal_contact_stratum").full_header.includes("(hLow : ∀ u, threshold≤u →"));
  const by=new Map(I.closure.modules.map(r=>[r.module,r]));
  add("62 unique current modules",I.closure.modules.length===62&&by.size===62);
  add("47 artifact-bearing rows",I.closure.modules.filter(r=>r.object).length===47);
  add("14 pending parents and own source",I.closure.modules.filter(r=>!r.object).length===15);
  add("correct own root",I.closure.root==="P196.CarrySwitchOriginalContactStratum");
  add("all own direct imports exact",eq(by.get(I.closure.root).imports,["P196.CarrySwitchOriginalContactApproach","P196.CarrySwitchCofinalProfile"]));
  const order=new Map(I.closure.topological_order.map((n,i)=>[n,i]));
  add("62 distinct topological rows",order.size===62&&I.closure.topological_order.length===62);
  for(const r of I.closure.modules){
    add(r.module+" dependency order",(r.imports||[]).every(n=>!by.has(n)||order.get(n)<order.get(r.module)));
    if(r.object){
      const p=I.providers.providers.find(p=>p.module===r.module);
      add(r.module+" source identity",!!p&&eq(p.source,r.source));
      add(r.module+" object identity",!!p&&eq(p.object,r.object));
      add(r.module+" imports",!!p&&eq(p.imports,r.imports));
    }
  }
  add("fresh current rank owner",eq(by.get("P196.CarrySwitchOriginalProfileSuccessor").source,I.rankSourcePin));
  add("rank owner remains uncompiled",by.get("P196.CarrySwitchOriginalProfileSuccessor").object===null);
  for(const c of I.contracts.contracts){
    add(c.qualified_name+" complete header hash",eq(H.textPin(c.full_header),c.header_identity));
    add(c.qualified_name+" complete defining hash",eq(H.textPin(c.full_declaration),c.declaration_identity));
    add(c.qualified_name+" current owner",eq(by.get(c.module).source,c.source));
    if(c.module==="P196.CarrySwitchCofinalProfile")add(c.qualified_name+" original whole source extent",I.profileSource.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
    else if(c.module==="P196.CarrySwitchOriginalProfileSuccessor")add(c.qualified_name+" current owner extent",I.rankSource.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
    else if(c.module==="P196.CarrySwitchOriginalContactApproach")add(c.qualified_name+" exact parent extent",I.parentAPI.whole_source_utf8.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
    else {
      const prior=I.parentAPI.direct_defining_contracts.contracts.find(x=>x.qualified_name===c.qualified_name);
      add(c.qualified_name+" inherited complete contract",!!prior&&prior.full_declaration===c.full_declaration&&prior.full_header===c.full_header);
    }
  }
  add("exact inherited Int multiplication contract",eq(I.contracts.standard_arithmetic_contract,I.standardAPI.standard_arithmetic_contract));
  add("whole source addition",I.addition.source.before===""&&I.addition.source.after===I.source&&eq(I.addition.source.pin,I.sourcePin));
  add("whole driver addition",I.addition.driver.before===""&&I.addition.driver.after===I.driver&&eq(I.addition.driver.pin,I.driverPin));
  return {schema:"P196_CONTACT_STRATUM_STATIC_CHECKS_V1",status:checks.every(c=>c.pass)?"PASS":"FINDINGS",comparisons:checks.length,findings:checks.filter(c=>!c.pass),checks,execution:{static_javascript_only:true,lean:0,providers:0,types:0,endpoints:0,refs:0}};
}
