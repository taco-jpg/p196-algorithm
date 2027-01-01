function checkSquareCycle(d, textPin, nsAt) {
  const checks=[];
  const add=(name,ok)=>checks.push({name,ok:!!ok});
  const same=(a,b)=>a&&b&&["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
  const eq=(name,a,b)=>add(name,JSON.stringify(a)===JSON.stringify(b));
  const imp=s=>s.split("\n").filter(l=>/^import\s/.test(l)).flatMap(l=>l.slice(7).trim().split(/\s+/));
  const sources=new Map(d.module_sources.map(x=>[x.module,x]));
  const nodes=new Map(d.closure.nodes.map(n=>[n.module,n]));
  add("whole source identity",same(textPin(d.source.raw),d.source.pin));
  add("whole driver identity",same(textPin(d.driver.raw),d.driver.pin));
  eq("direct imports",imp(d.source.raw),["P196.OriginalMotifCycleBudget","P196.OriginalMotifSquareSafety"]);
  add("no proof holes or axiom declarations",!/\b(sorry|admit|axiom)\b/.test(d.source.raw.replace(/^#print axioms.*$/gm,"")));
  eq("declaration count",d.declarations.declarations.length,10);
  eq("private declarations",d.declarations.declarations.filter(x=>x.private).length,5);
  for(const r of d.declarations.declarations){
    add(r.name+" source owner",same(r.source,d.source.pin));
    eq(r.name+" complete source extent",d.source.raw.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);
    add(r.name+" declaration hash",same(textPin(r.full_declaration),r.declaration_identity));
    add(r.name+" header hash",same(textPin(r.full_header),r.header_identity));
    eq(r.name+" exact namespace",nsAt(d.source.raw,r.source_start_utf16),r.namespace);
  }
  eq("complete imported types",d.types.types.length,5);
  eq("source ordered audits",[...d.source.raw.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),d.types.ordered_axiom_audits);
  eq("driver ordered audits",[...d.driver.raw.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),d.types.ordered_axiom_audits);
  eq("four audits",d.types.ordered_axiom_audits.length,4);
  for(const r of d.types.types){
    add(r.name+" type source owner",same(r.source,d.source.pin));
    add(r.name+" type driver owner",same(r.driver,d.driver.pin));
    eq(r.name+" own declaration extent",d.source.raw.slice(r.source_declaration_start_utf16,r.source_declaration_end_utf16),r.full_declaration);
    eq(r.name+" complete driver extent",d.driver.raw.slice(r.driver_example_start_utf16,r.driver_example_end_utf16),r.full_imported_example);
    add(r.name+" example hash",same(textPin(r.full_imported_example),r.example_identity));
    add(r.name+" complete quantified example",r.full_imported_example.startsWith("example : ∀ "));
    add(r.name+" exact theorem or defining equation",r.kind==="theorem"?r.full_imported_example.trimEnd().endsWith(r.qualified_name):r.full_imported_example.includes("canonicalHalf A = A.take (A.length / 2)"));
  }
  eq("32 complete defining contracts",d.contracts.contracts.length,32);
  eq("nine whole defining suppliers",d.contracts.whole_suppliers.length,9);
  for(const w of d.contracts.whole_suppliers)add(w.module+" whole defining-source hash",same(textPin(w.full_source_utf8),w.source));
  for(const r of d.contracts.contracts){
    const w=d.contracts.whole_suppliers.find(x=>x.module===r.module);
    add(r.qualified_name+" defining owner",w&&same(w.source,r.source));
    eq(r.qualified_name+" defining extent",w.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);
    add(r.qualified_name+" declaration hash",same(textPin(r.full_declaration),r.declaration_identity));
    add(r.qualified_name+" header hash",same(textPin(r.full_header),r.header_identity));
    eq(r.qualified_name+" actual namespace",nsAt(w.full_source_utf8,r.source_start_utf16),r.namespace);
    add(r.qualified_name+" current owner join",same(nodes.get(r.module).source,r.source));
  }
  eq("12 SDK contracts",d.sdk.contracts.length,12);
  for(const w of d.sdk.whole_sources){
    add(w.module+" official whole hash",same(textPin(w.full_source_utf8),w.source));
    add(w.module+" exact official release",/\/leanprover\/lean4\/(?:blob\/)?v4\.19\.0\//.test(w.official_url));
  }
  for(const r of d.sdk.contracts){
    const w=d.sdk.whole_sources.find(x=>x.module===r.module);
    add(r.qualified_name+" SDK owner",w&&same(w.source,r.source));
    eq(r.qualified_name+" complete SDK extent",w.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);
    add(r.qualified_name+" SDK declaration hash",same(textPin(r.full_declaration),r.declaration_identity));
    add(r.qualified_name+" SDK header hash",same(textPin(r.full_header),r.header_identity));
  }
  const route=d.sdk.default_import_route;
  for(const r of route)add(r.path+" official import-route hash",same(textPin(r.full_source_utf8),r.source));
  add("default Init imports data",route.find(x=>x.path==="Init.lean").full_source_utf8.includes("import Init.Data\n"));
  add("default data imports List",route.find(x=>x.path==="Init/Data.lean").full_source_utf8.includes("import Init.Data.List\n"));
  add("default List imports TakeDrop",route.find(x=>x.path==="Init/Data/List.lean").full_source_utf8.includes("import Init.Data.List.TakeDrop\n"));
  eq("current127 pool",d.providers.providers.length,127);
  eq("current1033 exclusions",d.context.excluded_source_ids.length,1033);
  eq("18 project modules",d.closure.nodes.length,18);
  eq("14 qualified parents",d.closure.nodes.filter(n=>n.current_qualification).length,14);
  const pos=new Map(d.closure.topological_order.map((m,i)=>[m,i]));
  for(const n of d.closure.nodes){
    const w=sources.get(n.module);
    add(n.module+" whole source readback",w&&same(textPin(w.raw),n.source));
    eq(n.module+" literal import list",imp(w.raw),n.imports);
    if(n.current_qualification){
      const q=n.current_qualification;
      add(n.module+" exact current row locator",same(q.document,d.providers_pin)&&q.path[0]==="providers"&&Number.isInteger(q.path[1])&&q.path[1]>=0);
      const r=d.providers.providers[q.path[1]];
      eq(n.module+" current module",r.module,n.module);
      add(n.module+" current source",same(r.source,n.source));
      add(n.module+" current object",same(r.object,n.object));
      eq(n.module+" preserved import scope",r.imports,n.imports);
    }else add(n.module+" no invented accepted object",n.object===null);
    for(const m of n.imports)add(n.module+" supplier order "+m,nodes.has(m)?pos.get(m)<pos.get(n.module):/^(Init|Std|Lean)(\.|$)/.test(m));
  }
  add("fresh own source unconsumed",!d.context.excluded_source_ids.includes(d.source.pin.git_blob));
  for(const r of d.addition.documents){
    add(r.role+" full addition after hash",same(textPin(r.after.utf8),r.after.pin));
    add(r.role+" full addition before hash",same(textPin(r.before.utf8),r.before.pin));
    eq(r.role+" exact forward",r.before.utf8.slice(0,r.forward.at_utf16)+r.forward.insert_utf8+r.before.utf8.slice(r.forward.at_utf16+r.forward.remove_utf8.length),r.after.utf8);
    eq(r.role+" exact inverse",r.after.utf8.slice(0,r.inverse.at_utf16)+r.inverse.insert_utf8+r.after.utf8.slice(r.inverse.at_utf16+r.inverse.remove_utf8.length),r.before.utf8);
  }
  const main=d.declarations.declarations.find(r=>r.name==="returning_cycle_half_certificate").full_header;
  add("one initial square premise",main.includes("(hB : (f 0).motif = B ++ B)")&&!main.includes("∀ j, (f j).motif ="));
  add("full original Frame return",main.includes("(hreturn : f t = f 0)"));
  add("original base safety only",main.includes("(hsafe : ∀ j, j < t → noBadDFA.accepts ((f j).word 0))"));
  add("exact caps and center through halfFrame",main.includes("halfFrame (f j.val) (canonicalHalf (f j.val).motif)"));
  add("exact full-word reparameterization",main.includes("(C.frame j).word (2*k+1) = (f j.val).word k"));
  add("strict motif-length descent",main.includes("(C.frame j).motif.length < (f j.val).motif.length"));
  return {schema:"P196_ORIGINAL_MOTIF_SQUARE_CYCLE_STATIC_CHECKS_V1",comparisons:checks.length,passed:checks.filter(x=>x.ok).length,findings:checks.filter(x=>!x.ok),checks,scope:"Pure source/type/contract/closure text checks; no kernel or compiler execution and no native acceptance claim."};
}
