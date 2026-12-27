function renderPositiveTrieSources(d,genericTemplate,numericTemplate){
 if(d.trieStates!==26)throw Error("Exact 26-node constructor required");
 const list=xs=>"["+xs.join(", ")+"]";
 const prefixes=d.prefixes.map(list).join(",\n  ");
 const children=d.children.map(row=>"#["+row.map(j=>j===null?"none":"some ⟨"+j+", by decide⟩").join(", ")+"]").join(",\n  ");
 const clauses=d.accepted.positives.map(r=>"(withPositiveTrie M).run (withPositiveTrie M).start "+list(r.word.pairs)+" = freshState N ("+r.state+" : Fin 26)").join(" ∧\n    ");
 let tuple="rfl";for(let i=d.accepted.positives.length-2;i>=0;i--)tuple="⟨rfl, "+tuple+"⟩";
 const generic=genericTemplate.replace("@@PREFIXES@@",prefixes).replace("@@CHILDREN@@",children).replace("@@CLAUSES@@",clauses).replace("@@TUPLE@@",tuple);
 const numeric=numericTemplate.replace("@@BASE_RUNS@@",d.baseRuns.join(", "));
 if(generic.includes("@@")||numeric.includes("@@"))throw Error("Unresolved source placeholder");
 return {generic,numeric};
}