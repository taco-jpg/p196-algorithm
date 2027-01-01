function checkActualContactDescent(x, H) {
  const checks = [];
  function canonical(v) {
    if (Array.isArray(v)) return v.map(canonical);
    if (v && typeof v === "object")
      return Object.fromEntries(Object.keys(v).sort().map(k => [k,canonical(v[k])]));
    return v;
  }
  const same = (a,b) => JSON.stringify(canonical(a)) === JSON.stringify(canonical(b));
  function ck(label, passed) { checks.push({label,passed:!!passed}); }
  const p=x.packet, source=x.source, driver=x.driver, A=x.API;
  ck("whole source identity",same(H.textPin(source),p.source));
  ck("whole driver identity",same(H.textPin(driver),p.driver));
  ck("source packet source text",p.whole_source_utf8===source);
  ck("source packet driver text",p.whole_driver_utf8===driver);
  ck("API subject source",same(A.subject.source,p.source));
  ck("API subject driver",same(A.subject.driver,p.driver));
  ck("API subject module",A.subject.module===p.module);
  ck("API subject namespace",A.subject.namespace===p.namespace);
  ck("API whole source",A.whole_source_utf8===source);
  ck("API complete driver",A.complete_public_type_driver.whole_utf8===driver);
  ck("exact two declarations",A.own_declarations.length===2);
  ck("exact two complete types",A.public_types.length===2);
  ck("exact two audits",A.ordered_audits.length===2);
  ck("literal audit ordering",same(A.ordered_audits,p.ordered_audits));
  ck("source-only status",A.status==="COMPLETE_SOURCE_AND_IMPORTED_TYPES_NATIVE_PENDING");
  ck("no native execution",A.execution.native_execution===false);
  ck("outside fixed Guard35",A.execution.outside_fixed_guard35===true);
  ck("no current compiled subject",A.execution.subject_object===null);
  const namespace=x.namespace_correction;
  ck("namespace corrected source exact",namespace.source_full_after===source);
  ck("namespace corrected driver exact",namespace.driver_full_after===driver);
  ck("namespace source forward inverse",namespace.source_full_before.replace(namespace.before,namespace.after)===source &&
    source.replace(namespace.after,namespace.before)===namespace.source_full_before);
  ck("namespace driver forward inverse",namespace.driver_full_before.replace(namespace.before,namespace.after)===driver &&
    driver.replace(namespace.after,namespace.before)===namespace.driver_full_before);
  for (let i=0;i<2;i++) {
    const d=A.own_declarations[i], t=A.public_types[i], r=p.declarations[i], n=r.name;
    ck(n+" name",d.name===n && d.qualified_name===p.namespace+"."+n);
    ck(n+" public theorem",d.kind==="theorem" && d.visibility==="public");
    ck(n+" source owner",same(d.source,p.source));
    ck(n+" exact header",d.full_header===r.header);
    ck(n+" exact body",d.full_declaration===r.header+r.body);
    ck(n+" whole extent",source.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
    ck(n+" header digest",same(H.textPin(d.full_header),d.header_identity));
    ck(n+" whole digest",same(H.textPin(d.full_declaration),d.declaration_identity));
    ck(n+" complete source type",t.complete_source_type===r.header.slice(("theorem "+n).length).trimStart());
    ck(n+" full example",t.complete_imported_example===r.full_imported_example);
    ck(n+" example whole extent",driver.slice(t.driver_example_start_utf16,t.driver_example_end_utf16)===t.complete_imported_example);
    ck(n+" example digest",same(H.textPin(t.complete_imported_example),t.imported_example_identity));
    ck(n+" source header bound",t.complete_source_header===d.full_header);
    ck(n+" source type owner",same(t.source,p.source));
    ck(n+" driver type owner",same(t.driver,p.driver));
    ck(n+" explicit exact application",t.complete_imported_example==="example"+r.header.slice(("theorem "+n).length)+
      " := by\n  exact "+p.namespace+"."+n+"\n    "+r.args);
  }
  const ownNames=A.own_declarations.map(d=>d.name);
  ck("all source theorem declarations",same([...source.matchAll(/^theorem\s+([A-Za-z0-9_]+)/gm)].map(m=>m[1]),ownNames));
  ck("all driver examples", [...driver.matchAll(/^example(?:\s|$)/gm)].length===2);
  ck("source audit names",same([...source.matchAll(/^#print axioms (.+)$/gm)].map(m=>p.namespace+"."+m[1]),p.ordered_audits));
  ck("driver audit names",same([...driver.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),p.ordered_audits));
  ck("correct namespace imported",source.includes("open P196.OriginalArithmeticGuard.FinitePredecessorCoverage (iterate)"));
  ck("old bad namespace absent",!source.includes("open N152CarrySeparation.CarrySwitchOriginalFirstReserveLoss (actualStock)"));
  const first=A.own_declarations[0].full_header, least=A.own_declarations[1].full_header;
  const donor=x.donor_API.own_declarations[0].full_header;
  ck("first result literal from original donor",first.slice(first.indexOf("    ∃ g r i"))===donor.slice(donor.indexOf("    ∃ g r i")));
  ck("arbitrary ActualProfile input",first.includes("(hc : ActualProfile q L threshold c)") &&
    !first.includes("GreatestActual") && !first.includes("hLow"));
  ck("global least-rank premise explicit",least.includes("(hLeast : ∀ d : Candidate, ActualProfile q L threshold d →\n      candidateRank c≤candidateRank d)"));
  ck("positive complete return explicit",first.includes("(hp : 0<p)") &&
    first.includes("(hReturn : iterate profileSuccessor p c=c)"));
  ck("same contact coordinates retained",first.includes("∃ profile : Fin (contactRank c r) → Option Nat") &&
    first.includes("(∀ hi : i<contactRank c r, profile ⟨i,hi⟩=some v.toNat)"));
  ck("same actual endpoint retained",first.includes("K (n+t)") && first.includes("K ((n+t)+j)"));
  ck("fixed profile precedes duration reserves",first.indexOf("∃ profile")<first.indexOf("∀ H T Q S K"));
  ck("strict positive rank descent",first.includes("0<candidateRank (contactCandidate c r profile)") &&
    first.includes("candidateRank (contactCandidate c r profile)<candidateRank c"));
  const C=x.contracts.contracts;
  ck("all 35 complete contracts",C.length===35);
  ck("unique full contract names",new Set(C.map(c=>c.qualified_name)).size===C.length);
  for(const c of C) {
    const raw=x.source_texts[c.source.git_blob];
    ck(c.qualified_name+" source available",typeof raw==="string");
    if(typeof raw!=="string")continue;
    ck(c.qualified_name+" source digest",same(H.textPin(raw),c.source));
    ck(c.qualified_name+" exact declaration",raw.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
    ck(c.qualified_name+" literal header",c.full_declaration.startsWith(c.full_header));
    ck(c.qualified_name+" header digest",same(H.textPin(c.full_header),c.header_identity));
    ck(c.qualified_name+" declaration digest",same(H.textPin(c.full_declaration),c.declaration_identity));
    const owner=x.closure.modules.find(r=>r.module===c.module);
    ck(c.qualified_name+" current closure owner",owner && same(owner.source,c.source));
  }
  const G=x.closure, roots=new Map(G.modules.map(r=>[r.module,r])), order=G.topological_order;
  ck("closure unique modules",roots.size===G.modules.length);
  ck("closure exact order set",same([...order].sort(),[...roots.keys()].sort()));
  ck("closure root source",same(roots.get(p.module).source,p.source));
  ck("closure root imports",same(roots.get(p.module).imports,[
    "P196.CarrySwitchOriginalActualContactApproach","P196.CarrySwitchOriginalContactDescent"]));
  ck("subject is last topological node",order[order.length-1]===p.module);
  for(const r of G.modules)for(const dep of r.imports||[]) {
    if(!dep.startsWith("P196."))continue;
    ck(r.module+" imports "+dep,roots.has(dep) && order.indexOf(dep)<order.indexOf(r.module));
  }
  ck("current34 adoption literal",same(G.current_authority.actual34_adoption,x.current_authority.actual34_adoption));
  ck("current960 boundary literal",same(G.current_authority.current960,x.current_authority.current960));
  ck("current58 original artifact table literal",same(G.current_authority.actual58,x.current_authority.actual58));
  ck("no new provider credit",G.scope.no_new_provider_or_type_credit===true);
  ck("same complete API closure document",same(A.complete_source_closure.document,H.textPin(x.closure_raw)));
  ck("same complete API contract document",same(A.direct_defining_contracts.document,H.textPin(x.contracts_raw)));
  ck("current parent source exact",same(x.parent_API.subject.source,x.parent_source));
  const pd=x.parent_API.own_declarations.find(d=>d.name==="actual_cofinal_finite_contact_approaches");
  const pc=C.find(c=>c.name==="actual_cofinal_finite_contact_approaches");
  ck("parent full cofinal header literal",pd && pd.full_header===pc.full_header);
  ck("parent full cofinal declaration literal",pd && pd.full_declaration===pc.full_declaration);
  const failures=checks.filter(c=>!c.passed);
  return {schema:"P196_ACTUAL_CONTACT_DESCENT_STATIC_CHECKS_V1",status:failures.length?"FAILED":"PASS",
    comparisons:checks.length,failures:failures.length,checks,execution:{
      Lean:false,provider:false,imported_type:false,observer:false,original_endpoint:false,ref:false}};
}
