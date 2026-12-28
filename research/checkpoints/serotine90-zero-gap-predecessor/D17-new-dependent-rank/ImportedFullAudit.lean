import P196.Direct196Nongrowth.D17NewDependentRankCuts

namespace P196.Direct196Nongrowth.D17NewDependentRankCutsAudit
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
open P196.Direct196Nongrowth.D17NewDependentRankCuts
set_option autoImplicit false

example : CheckedRows rankTree SevenColumn.prefixPredecessors := checked_rows
example : rankTree.All (fun w _r => w.length = 5 ∧
    EarlierFiveAncestryCuts.shortWidthConflict w = true) := checked_widths
example : cutRoots.all (checkInitial rankTree 4) = true := checked_initials
example : cutRoots.length = 142 := cut_root_count
example (n t : Nat) (hn : 0 < n) (ht : 5 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L) : ¬ (wordPrefix (columnSum d L) 5 ∈ cutRoots) :=
  numeric_after_five_no_new_dependent_prefix n t hn ht d L hd hL

#print axioms checked_rows
#print axioms checked_widths
#print axioms checked_initials
#print axioms cut_root_count
#print axioms numeric_after_five_no_new_dependent_prefix
end P196.Direct196Nongrowth.D17NewDependentRankCutsAudit
