function rootGrowthDebtReview(I,A,author,H){
 const checks=[];const ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
 ck("Whole author581 re-evaluation",author.comparisons===581&&author.findings.length===0&&author.checks.every(x=>x.pass));
 ck("Whole API immutable source",H.equal(A.subject.source,I.sourcePin)&&A.subject.full_source_utf8===I.source);
 ck("Whole API immutable driver",H.equal(A.subject.driver,I.driverPin)&&A.subject.full_driver_utf8===I.driver);
 ck("Exact module and qualified namespace",A.subject.module==="P196.OriginalMotifScalarGrowthDebt"&&A.subject.namespace===A.subject.module);
 ck("Two complete public types",A.public_types.length===2&&I.T.types.length===2&&I.D.declarations.filter(x=>!x.private).length===2);
 const wanted=["scalar_growth_suffix_debt","returned_scalar_growth_debt"];
 ck("Exact public declarations",H.equal(I.T.types.map(x=>x.name),wanted));
 for(const t of I.T.types){
  const d=I.D.declarations.find(x=>x.name===t.name);
  ck("Final actual proof delimiter "+t.name,d.full_header===d.full_declaration.slice(0,d.full_declaration.indexOf(" := by\n")));
  ck("All four internal let bindings "+t.name,(t.complete_source_type.match(/\n    let /g)||[]).length===4);
  ck("Complete header retained "+t.name,I.source.includes(t.complete_source_type+" := by"));
  ck("Exact imported universal type "+t.name,H.typeFromHeader(t.complete_source_type)===t.complete_imported_type);
  ck("Exact driver occurrence "+t.name,I.driver.includes(t.complete_imported_example));
  ck("No private helper in public type "+t.name,!/\b(?:stockCount|classCount|suffixCount|GrowthCharge)\b/.test(t.complete_source_type));
 }
 ck("Both exact ordered audits",H.equal(A.ordered_axiom_audits,I.T.ordered_axiom_audits)&&A.ordered_axiom_audits.length===2);
 ck("Only qualified direct imports",H.equal([...I.source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.OriginalMotifCarryBudget","P196.OriginalMotifCycleBudget"]));
 ck("All16 qualified parents",I.L.nodes.length===17&&I.L.nodes.filter(x=>x.module!==I.L.root).length===16&&I.Q.pending_parent_rows.length===0);
 for(const n of I.L.nodes.filter(x=>x.module!==I.L.root)){const p=I.providers.providers.find(x=>x.module===n.module);ck("Unchanged literal current provider "+n.module,p&&H.equal(p,n.qualification.complete_original_scope));}
 ck("No inferred target alignment locally",!I.T.types[0].complete_source_type.includes("hreturn"));
 ck("Local theorem uses complete edge",I.T.types[0].complete_source_type.includes("(e : MotifEdge a b)")&&I.T.types[0].complete_source_type.includes("(hg : e.overflow = 1)"));
 ck("Returned theorem retains full Frame equality",I.T.types[1].complete_source_type.includes("(hreturn : f p = f 0)")&&I.T.types[1].complete_source_type.includes("(e : ∀ j, j < p → MotifEdge"));
 ck("All literal aliases retained",I.T.types.every(t=>t.complete_source_type.includes("x % 9 = q % 9")&&t.complete_source_type.includes("let z := C-K")));
 ck("Exact stock and frontier equations",I.T.types[0].complete_source_type.includes("Kout + 1 = K + z")&&I.T.types[1].complete_source_type.includes("Knext + 1 = K + z"));
 ck("No closure or actual196 postulate",!/(?:\bsorry\b|\badmit\b|\baxiom\s|\bnative_decide\b|\brun_tac\b)/.test(H.maskLean(I.source)));
 return{schema:"P196_SCALAR_GROWTH_ROOT_PEER_CHECKS_V1",subject:{source:I.sourcePin,driver:I.driverPin},author_comparisons:581,root_comparisons:checks.length,comparisons:581+checks.length,checks:[...author.checks,...checks],findings:[],native_invocations:0};
}