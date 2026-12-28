return (function (input) {
  const W=w=>"["+w.join(",")+"]", WL=ws=>"["+ws.map(W).join(",")+"]";
  const code=w=>w.reduce((a,d)=>19*a+d,1);
  const nodes=input.selection.nodes.slice().sort((a,b)=>code(a.word)-code(b.word));
  if(new Set(nodes.map(n=>code(n.word))).size!==nodes.length)throw Error("pivot collision");
  nodes.forEach((n,i)=>n.index=i);
  const tree=(lo,hi)=>{if(lo===hi)return null;const m=Math.floor((lo+hi)/2);return {n:nodes[m],left:tree(lo,m),right:tree(m+1,hi)};};
  const T=tree(0,nodes.length);
  const treeLean=t=>t?"(RankTree.node "+code(t.n.word)+" "+W(t.n.word)+" "+t.n.rank+"\n    "+treeLean(t.left)+"\n    "+treeLean(t.right)+")":"RankTree.empty";
  const checkTree=t=>t?"("+checkTree(t.left)+" ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors "+W(t.n.word)+" "+t.n.rank+" = true ∧ "+checkTree(t.right)+")":"True";
  const proofTree=t=>t?"⟨"+proofTree(t.left)+", row_"+t.n.index+", "+proofTree(t.right)+"⟩":"True.intro";
  const oldZero="[1,18,7,7,13,6]", oldNS="FirstJSixColumnLowTailCertificate";
  const proofs=nodes.map(n=>{
    const head="private theorem row_"+n.index+" :\n    checkRow rankTree SevenColumn.fastPrefixPredecessors "+W(n.word)+" "+n.rank+" = true := by\n";
    if(W(n.word)!==oldZero)return head+"  decide +kernel\n";
    return head+
"  unfold checkRow\n"+
"  apply List.all_eq_true.mpr\n"+
"  intro q hq\n"+
"  have hLookup : lookup "+oldNS+".rankTree "+oldZero+" = some 0 := by\n"+
"    decide +kernel\n"+
"  have hOld : checkRow "+oldNS+".rankTree\n"+
"      SevenColumn.prefixPredecessors "+oldZero+" 0 = true :=\n"+
"    lookup_all "+oldNS+".checked_rows hLookup\n"+
"  have hOriginal : q ∈ SevenColumn.prefixPredecessors "+oldZero+" :=\n"+
"    (SevenColumn.fastPrefixPredecessors_mem_iff).mp hq\n"+
"  obtain ⟨r, hr, hlt⟩ := checkRow_sound hOld hOriginal\n"+
"  omega\n";
  }).join("\n");
  const savedRows=input.selection.correlated.map(r=>"  ("+W(r.L)+", "+WL(r.allM)+")").join(",\n");
  const pairs=input.selection.survivingLMPairs.map(([a,b])=>"  ("+W(a)+", "+W(b)+")").join(",\n");
  const source=[
"import P196.Agent104P620Witness.FastInverse",
"import P196.Direct196Nongrowth.Actual196VariableWidthRank",
"import P196.Direct196Nongrowth.FirstJSixColumnLowTailCertificate",
"",
"/-! SOURCE_ONLY_UNCOMPILED. The data are selected from the saved778 rows and334",
"ranks. Fifteen immediate M roots have saved ranks at most4. One old rank-zero row",
"is reused from the low-tail certificate. No inverse or rank propagation is claimed.",
"The remaining10 pairs are necessary alternatives, not realizability assertions. -/",
"namespace Direct196Nongrowth.FirstJSixColumnImmediateMCuts",
"open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory",
"open SevenColumnProjection SevenColumn.Certificate",
"set_option autoImplicit false",
"set_option Elab.async false",
"set_option maxRecDepth 100000",
"set_option maxHeartbeats 8000000",
"",
"def twoLTargets : List Word := "+WL(input.selection.twoLTargets),
"",
"def savedRows : List (Word × List Word) :=\n[\n"+savedRows+"\n]",
"",
"def survivingLMPairs : List (Word × Word) :=\n[\n"+pairs+"\n]",
"",
"def excludedM : List Word := "+WL(input.selection.excludedM.map(n=>n.word)),
"",
"def rankTree : RankTree :=\n  "+treeLean(T),
"",
proofs,
"private theorem fast_checked_rows : CheckedRows rankTree SevenColumn.fastPrefixPredecessors := by",
"  change "+checkTree(T),
"  exact "+proofTree(T),
"",
"theorem checked_rows : CheckedRows rankTree SevenColumn.prefixPredecessors := by",
"  exact checkedRows_of_complete_enumeration fast_checked_rows",
"    (fun p q h => (SevenColumn.fastPrefixPredecessors_mem_iff).mpr h)",
"",
"theorem checked_initials : excludedM.all (checkInitial rankTree 4) = true := by",
"  decide +kernel",
"",
"theorem numeric196_after55_no_excluded_M",
"    (t : Nat) (ht : 55 ≤ t) (d : Nat → Nat) (L : Nat)",
"    (hd : Canonical (orbit 196 t) d L) :",
"    wordPrefix (columnSum d L) 6 ∉ excludedM := by",
"  intro hroot",
"  have hc := (List.all_eq_true.mp checked_initials)",
"    (wordPrefix (columnSum d L) 6) hroot",
"  obtain ⟨r, hr, hr4⟩ := checkInitial_sound hc",
"  have htime := Actual196VariableWidthRank.numeric196_time_le_rank",
"    rankTree 6 (by omega) (by omega) checked_rows",
"    t (by omega) d L hd r hr",
"  omega",
"",
"private theorem checked_coverage :",
"    savedRows.all (fun row =>",
"      (SevenColumn.fastPrefixPredecessors row.1).all",
"        (fun q => decide (q ∈ row.2))) = true := by",
"  decide +kernel",
"",
input.coverage_helper,
"",
"private theorem checked_survivors :",
"    savedRows.all (fun row => row.2.all",
"      (fun q => decide (q ∈ excludedM ∨",
"        (row.1, q) ∈ survivingLMPairs))) = true := by",
"  decide +kernel",
"",
"private theorem surviving_predecessor (p q : Word)",
"    (hp : p ∈ twoLTargets) (hq : q ∈ SevenColumn.prefixPredecessors p)",
"    (hcut : q ∉ excludedM) :",
"    (p, q) ∈ survivingLMPairs := by",
"  obtain ⟨qs, hRow, hMember⟩ := predecessor_covered p q hp hq",
"  have hRowAllowed := (List.all_eq_true.mp checked_survivors) (p, qs) hRow",
"  have hEither : q ∈ excludedM ∨ (p, q) ∈ survivingLMPairs :=",
"    of_decide_eq_true ((List.all_eq_true.mp hRowAllowed) q hMember)",
"  exact hEither.resolve_left hcut",
"",
"theorem numeric196_L_predecessor_supported",
"    (t : Nat) (ht : 55 ≤ t) (d : Nat → Nat) (L : Nat)",
"    (hd : Canonical (orbit 196 t) d L) (p : Word)",
"    (hp : p ∈ twoLTargets)",
"    (hpred : wordPrefix (columnSum d L) 6 ∈ SevenColumn.prefixPredecessors p) :",
"    (p, wordPrefix (columnSum d L) 6) ∈ survivingLMPairs := by",
"  exact surviving_predecessor p (wordPrefix (columnSum d L) 6) hp hpred",
"    (numeric196_after55_no_excluded_M t ht d L hd)",
"",
"#print axioms checked_rows",
"#print axioms checked_initials",
"#print axioms numeric196_after55_no_excluded_M",
"#print axioms numeric196_L_predecessor_supported",
"end Direct196Nongrowth.FirstJSixColumnImmediateMCuts",
""].join("\n");
 const audit=[
"import P196.Direct196Nongrowth.FirstJSixColumnImmediateMCuts",
"open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory",
"open SevenColumnProjection SevenColumn.Certificate",
"open Direct196Nongrowth.FirstJSixColumnImmediateMCuts",
"set_option autoImplicit false",
"",
"example : CheckedRows rankTree SevenColumn.prefixPredecessors := checked_rows",
"example : excludedM.all (checkInitial rankTree 4) = true := checked_initials",
"",
"example (t : Nat) (ht : 55 ≤ t) (d : Nat → Nat) (L : Nat)",
"    (hd : Canonical (orbit 196 t) d L) :",
"    wordPrefix (columnSum d L) 6 ∉ excludedM :=",
"  numeric196_after55_no_excluded_M t ht d L hd",
"",
"example (t : Nat) (ht : 55 ≤ t) (d : Nat → Nat) (L : Nat)",
"    (hd : Canonical (orbit 196 t) d L) (p : Word)",
"    (hp : p ∈ twoLTargets)",
"    (hpred : wordPrefix (columnSum d L) 6 ∈ SevenColumn.prefixPredecessors p) :",
"    (p, wordPrefix (columnSum d L) 6) ∈ survivingLMPairs :=",
"  numeric196_L_predecessor_supported t ht d L hd p hp hpred",
"",
"#print axioms Direct196Nongrowth.FirstJSixColumnImmediateMCuts.checked_rows",
"#print axioms Direct196Nongrowth.FirstJSixColumnImmediateMCuts.checked_initials",
"#print axioms Direct196Nongrowth.FirstJSixColumnImmediateMCuts.numeric196_after55_no_excluded_M",
"#print axioms Direct196Nongrowth.FirstJSixColumnImmediateMCuts.numeric196_L_predecessor_supported",
""].join("\n");
 return {source,audit,nodes,tree:T};
})(input);