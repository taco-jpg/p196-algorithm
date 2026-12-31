function reviewNumeric(api, source, H) {
  const checks=[];
  const check=(id,pass)=>checks.push({id,pass:!!pass});
  const samePin=(a,b)=>a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
  check("exact-numeric-source",samePin(H.textPin(source),{git_blob:"fc5f27a476277ffcde43eb3ba1da907fbe668dd7",bytes:15853,sha256:"354f2d3143f053534c5d8e96f0a06fa1e7c9b8c82004804280025661bfa40a94"}));
  check("api-source-equality",api.source_text===source);
  check("single-original-core-import",JSON.stringify(api.imports)===JSON.stringify(["P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"]));
  check("no-forbidden-proof-declarations",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(source.replace(/^#print axioms.*$/gm,"")));
  check("forty-declarations",api.own_declarations.length===40);
  check("thirteen-public-audits",api.audits.length===13);
  const ownNames=new Set();
  for(const d of api.own_declarations) {
    check("own-unique:"+d.name,!ownNames.has(d.name)); ownNames.add(d.name);
    check("own-source-span:"+d.name,source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);
    check("own-declaration-hash:"+d.name,samePin(H.textPin(d.full_declaration),d.declaration_identity));
    check("own-full-type-prefix:"+d.name,d.full_declaration.startsWith(d.full_type));
  }
  check("thirty-one-direct-contracts",api.direct_defining_contracts.length===31);
  check("thirteen-original-providers",api.whole_provider_sources.length===13);
  const providers=new Map(api.whole_provider_sources.map(x=>[x.module,x]));
  for(const p of providers.values()) {
    check("provider-source-hash:"+p.module,samePin(H.textPin(p.source_text),p.source));
    check("provider-import-list:"+p.module,JSON.stringify([...p.source_text.matchAll(/^import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]))===JSON.stringify(p.imports));
  }
  for(const d of api.direct_defining_contracts) {
    const p=providers.get(d.module);
    check("contract-provider:"+d.qualified_name,!!p);
    check("contract-span:"+d.qualified_name,!!p&&p.source_text.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);
    check("contract-hash:"+d.qualified_name,samePin(H.textPin(d.full_declaration),d.declaration_identity));
    check("contract-full-type-prefix:"+d.qualified_name,d.full_declaration.startsWith(d.full_type));
  }
  const audited=[...source.matchAll(/^#print axioms ([A-Za-z0-9_]+)/gm)].map(m=>m[1]);
  check("ordered-audits",JSON.stringify(audited)===JSON.stringify(api.audits.map(x=>x.name)));
  const c=api.source_context;
  check("historical-core-source-hash",samePin(H.textPin(c.historical_core_text),c.historical_core_pin));
  check("current-core-source-hash",samePin(H.textPin(c.current_core_text),c.current_core_pin));
  check("only-core-first-import-differs",c.historical_core_text.slice(c.historical_core_text.indexOf("\n"))===c.current_core_text.slice(c.current_core_text.indexOf("\n")));
  check("all-guarded-quantifiers-preserved",source.includes("theorem G_original_closed (L : Nat) (q : Nat → Nat)\n    (ha : Admissible L q) (hg : G (foldPrefix L q))"));
  check("no-fixed-candidate-import",!source.includes("W20")&&!source.includes("Construction"));
  return {schema:"p196-original-numeric-independent-static-checks-v1",checks:checks.length,findings:checks.filter(x=>!x.pass),all_checks:checks,native_calls:0};
}
