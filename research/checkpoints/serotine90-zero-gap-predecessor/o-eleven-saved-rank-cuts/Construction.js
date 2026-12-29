function buildOElevenSavedRankCuts436(projection) {
  const ns="P196.Direct196Nongrowth.OElevenSavedRankCuts";
  const roots=projection.selected.filter(x=>x.rank!==null).map(x=>x.word);
  const nodes=projection.closure.map((x,index)=>({word:x.word,rank:x.rank,saved_row:x.row.r,code:x.word.reduce((a,d)=>19*a+d,1),input_index:index})).sort((a,b)=>a.code-b.code);
  const fmt=w=>"["+w.join(",")+"]";
  nodes.forEach((x,i)=>x.name="fast_row_"+String(i).padStart(3,"0"));
  function tree(xs){
    if(!xs.length)return {term:"RankTree.empty",proof:"True.intro"};
    const k=Math.floor(xs.length/2),x=xs[k],left=tree(xs.slice(0,k)),right=tree(xs.slice(k+1));
    return {term:`(RankTree.node ${x.code} ${fmt(x.word)} ${x.rank}\n  ${left.term}\n  ${right.term})`,proof:`⟨${left.proof}, ${x.name}, ${right.proof}⟩`};
  }
  const t=tree(nodes),rootLiteral="[\n  "+roots.map(fmt).join(",\n  ")+"\n]";
  const rows=nodes.map(x=>`private theorem ${x.name} :
    checkRow rankTree SevenColumn.fastPrefixPredecessors ${fmt(x.word)} ${x.rank} = true := by
  decide +kernel
`).join("\n");
  const openings=`open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false`;
  const source=`import P196.Agent104P620Witness.FastInverse
import P196.Direct196Nongrowth.EarlierFiveAncestryCuts

/-!
Source-only certificate for eleven O prefixes. All 35 nodes, ranks, and
complete saved rows are copied from projection
b4a53391a9008e812c7c2da83ea9f16999cc3c9f of the existing 4096-row result.
No predecessor enumeration or rank propagation was executed to construct
this source. The private kernel checks are new proof obligations, pending
native verification. The five unranked O alternatives are not excluded.

Complete fast enumeration is transported through the existing membership
equivalence to the original prefix relation. The positive-seed age theorem
reuses EarlierFiveAncestryCuts.numeric_time_le_rank on the SAME supplied row.
-/
namespace ${ns}
${openings}
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def rankTree : RankTree :=
  ${t.term}

def cutRoots : List Word := ${rootLiteral}

${rows}
private theorem checked_fast_rows :
    CheckedRows rankTree SevenColumn.fastPrefixPredecessors := by
  exact ${t.proof}

theorem checked_rows :
    CheckedRows rankTree SevenColumn.prefixPredecessors := by
  exact checkedRows_of_complete_enumeration
    (tree := rankTree)
    (pred := SevenColumn.prefixPredecessors)
    (fast := SevenColumn.fastPrefixPredecessors)
    checked_fast_rows
    (fun p q h =>
      (SevenColumn.fastPrefixPredecessors_mem_iff (p := p) (s := q)).mpr h)

theorem checked_widths :
    rankTree.All (fun w _r => w.length = 5 ∧
      P196.Direct196Nongrowth.EarlierFiveAncestryCuts.shortWidthConflict w = true) := by
  decide

theorem checked_initials :
    cutRoots.all (checkInitial rankTree 3) = true := by
  decide

private theorem rank_age_conflict (t r : Nat)
    (ht : 4 ≤ t) (hr : r ≤ 3) (htr : t ≤ r) : False := by
  omega

/-- Every positive-seed canonical row at age at least four avoids the
eleven listed O prefixes. No occurrence premise or new width transport
is introduced, and the five unranked alternatives remain open. -/
theorem numeric_after_four_no_cut_prefix
    (n t : Nat) (hn : 0 < n) (ht : 4 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L) :
    ¬ (wordPrefix (columnSum d L) 5 ∈ cutRoots) := by
  intro hbad
  have hc := (List.all_eq_true.mp checked_initials)
    (wordPrefix (columnSum d L) 5) hbad
  obtain ⟨r, hr, hr3⟩ := checkInitial_sound hc
  have htime :=
    P196.Direct196Nongrowth.EarlierFiveAncestryCuts.numeric_time_le_rank
      rankTree checked_rows checked_widths n hn t d L r hd hL hr
  exact rank_age_conflict t r ht hr3 htime

#print axioms checked_rows
#print axioms checked_widths
#print axioms checked_initials
#print axioms numeric_after_four_no_cut_prefix

end ${ns}
`;
  const audit=`import ${ns}

${openings}

example :
    CheckedRows ${ns}.rankTree SevenColumn.prefixPredecessors :=
  ${ns}.checked_rows

example :
    ${ns}.rankTree.All (fun w _r => w.length = 5 ∧
      P196.Direct196Nongrowth.EarlierFiveAncestryCuts.shortWidthConflict w = true) :=
  ${ns}.checked_widths

example :
    ${ns}.cutRoots.all
      (checkInitial ${ns}.rankTree 3) = true :=
  ${ns}.checked_initials

example
    (n t : Nat) (hn : 0 < n) (ht : 4 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L) :
    ¬ (wordPrefix (columnSum d L) 5 ∈ (${rootLiteral} : List Word)) :=
  ${ns}.numeric_after_four_no_cut_prefix n t hn ht d L hd hL

#print axioms ${ns}.checked_rows
#print axioms ${ns}.checked_widths
#print axioms ${ns}.checked_initials
#print axioms ${ns}.numeric_after_four_no_cut_prefix
`;
  return {source,audit,nodes,roots,tree_term:t.term,tree_proof:t.proof,width_observations:nodes.map(x=>({word:x.word,shortWidthConflict:(x.word[0]!==x.word[4]||x.word[1]!==x.word[3]||x.word[2]%2!==0)&&(x.word[1]!==x.word[4]||x.word[2]!==x.word[3])})),qualification:"Only literal data selection, wordCode pivots, tree construction, and the existing shortWidthConflict Boolean were evaluated. No predecessor function or rank propagation was run."};
}
