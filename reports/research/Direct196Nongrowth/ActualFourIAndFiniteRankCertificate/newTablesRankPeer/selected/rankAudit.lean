import P196.Direct196Nongrowth.FourEarlierSecondRankCuts
set_option autoImplicit false
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
open P196.Direct196Nongrowth.FourEarlierSecondRankCuts

example : CheckedRows rankTree SevenColumn.prefixPredecessors := checked_rows
example : rankTree.All (fun w _r =>
    w.length = 5 ∧ P196.Direct196Nongrowth.EarlierFiveAncestryCuts.shortWidthConflict w = true) :=
  checked_widths
example : cutRoots.all (fun w => decide (lookup rankTree w = some 1)) = true :=
  checked_initials
example (n t : Nat) (hn : 0 < n) (ht : 2 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L) :
    ¬ (wordPrefix (columnSum d L) 5 ∈ cutRoots) :=
  numeric_after_two_no_rank_one_parent n t hn ht d L hd hL

#print axioms P196.Direct196Nongrowth.FourEarlierSecondRankCuts.checked_rows
#print axioms P196.Direct196Nongrowth.FourEarlierSecondRankCuts.checked_widths
#print axioms P196.Direct196Nongrowth.FourEarlierSecondRankCuts.checked_initials
#print axioms P196.Direct196Nongrowth.FourEarlierSecondRankCuts.numeric_after_two_no_rank_one_parent
