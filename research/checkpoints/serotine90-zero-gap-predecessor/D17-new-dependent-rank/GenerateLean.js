function buildD17DependentRankSource(nodes, newRows) {
  const word = w => "["+w.join(",")+"]";
  const code = w => w.reduce((a,d)=>19*a+d,1);
  const sorted = nodes.map(n=>({...n,pivot:code(n.word)})).sort((a,b)=>a.pivot-b.pivot);
  const label = i => "row_"+String(i).padStart(3,"0");
  function tree(lo,hi) {
    if(lo>=hi) return {body:"RankTree.empty",proof:"True.intro"};
    const m=Math.floor((lo+hi)/2),l=tree(lo,m),r=tree(m+1,hi),n=sorted[m];
    return {body:"(RankTree.node "+n.pivot+" "+word(n.word)+" "+n.rank+"\n  "+l.body+"\n  "+r.body+")",proof:"⟨"+l.proof+", "+label(m)+", "+r.proof+"⟩"};
  }
  const t=tree(0,sorted.length);
  const proofs=sorted.map((n,j)=>{
    const head="private theorem "+label(j)+" :\n    checkRow rankTree SevenColumn.prefixPredecessors "+word(n.word)+" "+n.rank+" = true := by\n";
    if(n.rank===0) return head+
      "  have hrow : SevenColumn.prefixPredecessors "+word(n.word)+" = [] :=\n"+
      "    D17First256Predecessors.rows_correct "+word(n.word)+" [] (by decide)\n"+
      "  change (SevenColumn.prefixPredecessors "+word(n.word)+").all\n"+
      "    (checkBelow rankTree 0) = true\n"+
      "  rw [hrow]\n  rfl\n";
    return head+"  decide\n";
  }).join("\n");
  const source="import P196.Direct196Nongrowth.EarlierFiveAncestryCuts\n"+
    "import P196.Direct196Nongrowth.D17First256Predecessors\n\n"+
    "/-! New dependency ranks from54 previously saved empty rows.\n"+
    "The54 emptiness proofs reuse the exact256-row theorem. The142 additional\n"+
    "rows are checked against the complete predecessor relation, not stored edges.\n"+
    "All196 nodes form a closed rank certificate of maximum rank4.\n"+
    "The three original D roots remain unresolved. -/\n"+
    "namespace P196.Direct196Nongrowth.D17NewDependentRankCuts\n"+
    "open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory\n"+
    "open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate\n"+
    "set_option autoImplicit false\nset_option Elab.async false\n"+
    "set_option maxRecDepth 100000\nset_option maxHeartbeats 8000000\n\n"+
    "def rankTree : RankTree :=\n  "+t.body+"\n\n"+
    "def cutRoots : List Word :=\n  ["+newRows.map(n=>word(n.word)).join(",\n   ")+"]\n\n"+
    proofs+"\n"+
    "theorem checked_rows : CheckedRows rankTree SevenColumn.prefixPredecessors := by\n"+
    "  exact "+t.proof+"\n\n"+
    "theorem checked_widths : rankTree.All (fun w _r =>\n"+
    "    w.length = 5 ∧ EarlierFiveAncestryCuts.shortWidthConflict w = true) := by decide\n\n"+
    "theorem checked_initials : cutRoots.all (checkInitial rankTree 4) = true := by decide\n\n"+
    "theorem cut_root_count : cutRoots.length = 142 := by decide\n\n"+
    "theorem numeric_after_five_no_new_dependent_prefix\n"+
    "    (n t : Nat) (hn : 0 < n) (ht : 5 ≤ t)\n"+
    "    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)\n"+
    "    (hL : 5 ≤ L) : ¬ (wordPrefix (columnSum d L) 5 ∈ cutRoots) := by\n"+
    "  intro hbad\n"+
    "  have hc := (List.all_eq_true.mp checked_initials)\n"+
    "    (wordPrefix (columnSum d L) 5) hbad\n"+
    "  obtain ⟨r, hr, hr4⟩ := checkInitial_sound hc\n"+
    "  have htime := EarlierFiveAncestryCuts.numeric_time_le_rank\n"+
    "    rankTree checked_rows checked_widths n hn t d L r hd hL hr\n"+
    "  omega\n\n"+
    "#print axioms checked_rows\n#print axioms checked_widths\n"+
    "#print axioms checked_initials\n#print axioms cut_root_count\n"+
    "#print axioms numeric_after_five_no_new_dependent_prefix\n"+
    "end P196.Direct196Nongrowth.D17NewDependentRankCuts\n";
  const audit="import P196.Direct196Nongrowth.D17NewDependentRankCuts\n\n"+
    "namespace P196.Direct196Nongrowth.D17NewDependentRankCutsAudit\n"+
    "open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory\n"+
    "open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate\n"+
    "open P196.Direct196Nongrowth.D17NewDependentRankCuts\n"+
    "set_option autoImplicit false\n\n"+
    "example : CheckedRows rankTree SevenColumn.prefixPredecessors := checked_rows\n"+
    "example : rankTree.All (fun w _r => w.length = 5 ∧\n"+
    "    EarlierFiveAncestryCuts.shortWidthConflict w = true) := checked_widths\n"+
    "example : cutRoots.all (checkInitial rankTree 4) = true := checked_initials\n"+
    "example : cutRoots.length = 142 := cut_root_count\n"+
    "example (n t : Nat) (hn : 0 < n) (ht : 5 ≤ t)\n"+
    "    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)\n"+
    "    (hL : 5 ≤ L) : ¬ (wordPrefix (columnSum d L) 5 ∈ cutRoots) :=\n"+
    "  numeric_after_five_no_new_dependent_prefix n t hn ht d L hd hL\n\n"+
    "#print axioms checked_rows\n#print axioms checked_widths\n"+
    "#print axioms checked_initials\n#print axioms cut_root_count\n"+
    "#print axioms numeric_after_five_no_new_dependent_prefix\n"+
    "end P196.Direct196Nongrowth.D17NewDependentRankCutsAudit\n";
  return {source,audit,sorted,private_row_proofs:sorted.length,reused_empty_row_proofs:sorted.filter(n=>n.rank===0).length,new_complete_row_checks:sorted.filter(n=>n.rank>0).length};
}
