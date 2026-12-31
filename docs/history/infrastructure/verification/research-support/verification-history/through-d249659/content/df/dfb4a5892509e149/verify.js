"use strict";
module.exports=function verify(I){
 const H=new Function(I.utilities.hash.body)(),D=new Function("return "+I.utilities.declaration.body)(),checks=[];
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),compact=s=>s.replace(/\s+/g,""),strip=s=>s.replace(/\/-[\s\S]*?-\//g,"").trim();
 const check=(name,pass)=>checks.push({name,pass:!!pass});
 const imports=s=>[...s.matchAll(/^import\s+([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 const queries=s=>[...s.matchAll(/^#print axioms\s+([^\n]+)$/gm)].map(m=>m[1].trim());
 function header(s,n){const x=D(s,n),i=x.indexOf(":=");if(i<0)throw Error("no assignment "+n);return x.slice(0,i).replace(/^(?:(?:private|protected|noncomputable)\s+)?(?:def|theorem|abbrev)\s+\S+/,"").trim();}
 function value(s,n){const x=D(s,n),i=x.indexOf(":=");return strip(x.slice(i+2));}
 for(const group of ["selected","origin","api","official","utilities"])for(const[k,v]of Object.entries(I[group]))check(group+" "+k+" exact byte identity",same(H.pin(v.body),v.pin));
 const S=I.selected,source=S.source.body,full=S.full.body,contracts=JSON.parse(S.contracts.body),plan=JSON.parse(S.plan.body),origin=JSON.parse(I.origin.providerPlan.body),target=plan.targets[0];
 const module="P196.Direct196Overflow.BActualEarlyPrefix",ns="Direct196Overflow.BActualEarlyPrefix",supplier="P196.Actual196NongrowthAdjacency.HDescendantForwardInvariantExclusions";
 check("exact direct imports",same(imports(source),["Lean",supplier]));
 check("no pending three-prefix import",!imports(source).some(x=>x.includes("BTenNonFourteenThirdLate")));
 check("private module and namespace both exact",source.includes("let supplier := \x60"+supplier)&&source.includes("let space := \x60"+supplier)&&I.api.HDescendant.body.includes("namespace "+supplier));
 check("exact six original private declarations",same([...new Set([...source.matchAll(/reuseEarlyPrefixOriginal\[(\w+)\]/g)].map(m=>m[1]))].sort(),["earlyDigit","earlyWidth","earlyNumber","early_canonical","early_number_eq_orbit","early_rows_checked"].sort()));
 for(const n of ["earlyDigit","earlyWidth","earlyNumber","early_canonical","early_number_eq_orbit","early_rows_checked"])check("original private supplier "+n,D(I.api.HDescendant.body,n).startsWith("private "));
 check("original digit table accessed by unchanged old accessor",compact(value(I.api.HDescendant.body,"earlyDigit"))===compact("(earlyDigits.getD t.val []).getD i 0"));
 check("original width is actual saved digit-list length",compact(value(I.api.HDescendant.body,"earlyWidth"))===compact("(earlyDigits.getD t.val []).length"));
 check("original row facts include3, digit bounds and leading positivity",compact(header(I.api.HDescendant.body,"early_rows_checked"))===compact(": ∀ t : Fin 100, 3≤earlyWidth t ∧ (∀ i : Fin (earlyWidth t), earlyDigit t i.val≤9) ∧ 0<earlyDigit t (earlyWidth t-1)"));
 check("original canonical witness uses same number/digits/width",compact(header(I.api.HDescendant.body,"early_canonical"))===compact("(t : Fin 100) : Canonical (earlyNumber t) (earlyDigit t) (earlyWidth t)"));
 check("original orbit identity has exact own time guard",compact(header(I.api.HDescendant.body,"early_number_eq_orbit"))===compact("(t : Nat) : ∀ ht : t<100, earlyNumber ⟨t,ht⟩=orbit 196 t"));
 check("canonical uniqueness returns width and in-width digits",compact(header(I.api.PalindromeBridge.body,"canonical_unique"))===compact("{n : Nat} {d e : Nat → Nat} {L W : Nat} (hd : Canonical n d L) (he : Canonical n e W) : L=W ∧ ∀ i,i<L → d i=e i"));
 check("public width uses original exact private width",compact(value(source,"earlyPrefixWidth"))===compact("reuseEarlyPrefixOriginal[earlyWidth] ix"));
 check("public prefix uses same original digit and width",compact(value(source,"earlyPrefix"))===compact("wordPrefix (columnSum (reuseEarlyPrefixOriginal[earlyDigit] ix) (earlyPrefixWidth ix)) k"));
 const n="actual_early_prefix_data",decl=D(source,n);
 check("public theorem exact guarded complete type",compact(header(source,n))===compact("(k t W : Nat) (d : Nat → Nat) (earlier : t<100) (can : Canonical (orbit 196 t) d W) (room : k≤W) : W=earlyPrefixWidth ⟨t,earlier⟩ ∧ wordPrefix (columnSum d W) k=earlyPrefix k ⟨t,earlier⟩"));
 check("same Fin100 index used throughout",decl.includes("let ix : Fin 100 := ⟨t,earlier⟩")&&decl.includes("reuseEarlyPrefixOriginal[early_number_eq_orbit] t earlier"));
 check("original canonical fact rewritten by exact orbit identity",compact(decl).includes(compact("have old := reuseEarlyPrefixOriginal[early_canonical] ix have number := reuseEarlyPrefixOriginal[early_number_eq_orbit] t earlier change reuseEarlyPrefixOriginal[earlyNumber] ix=orbit 196 t at number rw [number] at old exact old")));
 check("canonical uniqueness invoked once on given row and original early witness",(decl.match(/canonical_unique can earlierCan/g)||[]).length===1);
 check("actual width positivity follows original row check",compact(decl).includes(compact("have roomThree : 3≤W := by rw [width] exact (reuseEarlyPrefixOriginal[early_rows_checked] ix).1 have positive : 0<W := by omega")));
 check("reflected index bounded without outside-width digit equality",compact(decl).includes(compact("have reflectedLt (j : Nat) : W-1-j<W := by omega"))&&compact(decl).includes(compact("rw [digits j hj,digits (W-1-j) (reflectedLt j),width]")));
 check("both public outputs use same width witness",compact(decl).includes(compact("constructor · exact width")));
 check("generic prefix comparison uses exact range API",compact(decl).includes(compact("simp only [wordPrefix_eq_range_map] apply List.map_congr_left intro j hj have below : j<k := List.mem_range.mp hj exact columns j (by omega)")));
 check("accepted wordPrefix API exactly range-map",compact(header(I.api.ActualPrefix.body,"wordPrefix_eq_range_map"))===compact("(q : Nat → Nat) (k : Nat) : wordPrefix q k=(List.range k).map q"));
 check("official map_congr_left available in pinned Lean4.19",I.official.ListLemmas.body.includes("theorem map_congr_left")&&I.official.ListLemmas.body.includes("∀ a ∈ l, f a = g a"));
 check("official mem_range exact membership equivalence",I.official.NatRange.body.includes("theorem mem_range")&&I.official.NatRange.body.includes("m ∈ range n ↔ m < n"));
 const old=I.origin.oldThreePrefix.body,normalize=x=>compact(x.replace(/reuseTenEarly/g,"reuseEarlyPrefixOriginal"));
 const excerpt=(s,a,b)=>s.slice(s.indexOf(a),s.indexOf(b,s.indexOf(a)));
 check("canonical witness transport equals attributed old construction",normalize(excerpt(old,"have earlierCan :","obtain ⟨width,digits⟩"))===compact(excerpt(source,"have earlierCan :","obtain ⟨width,digits⟩")));
 check("coefficient transport equals attributed old construction",normalize(excerpt(old,"have columns (j : Nat)","change [columnSum"))===compact(excerpt(source,"have columns (j : Nat)","constructor")));
 check("all k permitted including zero",!header(source,n).includes("3≤k")&&!header(source,n).includes("0<k"));
 check("no new finite certificate or copied table",!/\bdecide\b|\bnative_decide\b|\bearlyDigits\b/.test(strip(source)));
 check("no unchecked proof escape",!/\b(?:sorry|admit|unsafe|implemented_by|run_meta)\b|^\s*axiom\s/m.test(source));
 check("source explicit uncompiled and English-only",source.includes("SOURCE_ONLY_UNCOMPILED")&&!/[\u3400-\u9fff]/.test(source));
 for(const c of contracts){
  const simple=c.name.split(".").at(-1);
  check("complete public header "+simple,compact(header(source,simple))===compact(c.header));
  if(c.kind==="definition"){
   check("literal definition body "+simple,compact(value(source,simple))===compact(c.body));
   check("full audit exact rfl body "+simple,compact(full).includes(compact(c.name+" "+c.arguments+" = ("+c.body+") := rfl")));
  }else{
   check("full audit exact public theorem type",compact(full).includes(compact("example "+c.header+" :=")));
   check("full audit exact theorem application",compact(full).includes(compact(c.name+" "+c.arguments)));
  }
 }
 for(const[k,v]of [["source",source],["full",full],["imported",S.imported.body]])check(k+" exact ordered three queries",same(queries(v),contracts.map(c=>c.name)));
 check("full/imported audits import only selected target",same(imports(full),[module])&&same(imports(S.imported.body),[module]));
 check("whole27 original provider rows retained",same(plan.providers,origin.providers)&&Object.keys(plan.providers).length===27);
 check("zero pending suppliers",Object.keys(plan.pending_providers).length===0&&plan.pending_provider_count===0);
 check("one exact source-only target",plan.targets.length===1&&target.module===module&&target.status==="SOURCE_ONLY_UNCOMPILED"&&target.object===null);
 check("exact source/full/imported target pins",same(target.source,S.source.pin)&&same(target.audit,S.full.pin)&&same(target.imported_audit,S.imported.pin));
 check("literal contracts and stage counts",same(target.contracts,contracts)&&same(target.source_stage_query_contract,[3,0,3,3])&&target.full_theorem_count===1&&target.predicate_bodies===2);
 const all={...plan.providers,[module]:target},graph=plan.graph,order=plan.topological_order,pos=new Map(order.map((m,i)=>[m,i]));
 check("28nodes43projectedges",Object.keys(all).length===28&&Object.keys(graph).length===28&&plan.node_count===28&&plan.project_import_edges===43&&Object.values(graph).reduce((n,im)=>n+im.filter(x=>x.startsWith("P196.")).length,0)===43);
 check("all row imports literal",Object.entries(all).every(([m,r])=>same(r.imports,graph[m])));
 check("complete acyclic order",order.length===28&&pos.size===28&&Object.entries(graph).every(([m,im])=>im.filter(x=>x.startsWith("P196.")).every(x=>x in all&&pos.get(x)<pos.get(m))));
 const seen=new Set();function visit(m){if(seen.has(m))return;seen.add(m);for(const x of graph[m])if(x.startsWith("P196."))visit(x);}visit(module);
 check("all28 nodes reachable",seen.size===28&&plan.reachable_node_count===28);
 check("only Lean and Std standard roots",same(plan.standard_roots,["Lean","Std"]));
 check("old accepted supplier identity unchanged",plan.providers[supplier].source.git_blob===I.api.HDescendant.pin.git_blob&&plan.providers[supplier].source.sha256===I.api.HDescendant.pin.sha256&&plan.providers[supplier].source.bytes===I.api.HDescendant.pin.bytes);
 check("no external execution claimed",Object.values(I.scope.operations).every(x=>x===0));
 return {schema:"p196-generic-early-prefix-author-check-result-v1",status:checks.every(c=>c.pass)?"PASS_AUTHOR_SOURCE_STATEMENT_API_CHECKS":"CHECK_FAILURE",passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,operations:I.scope.operations,qualification:"Author source/API/statement checks only. No old early table, orbit, accepted provider or Lean source is executed."};
};
