import P196.Direct196Nongrowth.FourEarlierEmptyRankCuts
set_option autoImplicit false
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
open P196.Direct196Nongrowth.FourEarlierEmptyRankCuts

example : CheckedRows rankTree SevenColumn.prefixPredecessors := checked_rows
example : rankTree.All (fun w _r =>
    w.length = 5 ∧ P196.Direct196Nongrowth.EarlierFiveAncestryCuts.shortWidthConflict w = true) :=
  checked_widths
example : emptyRoots.all (fun w => decide (lookup rankTree w = some 0)) = true :=
  checked_initials
example (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L) :
    ¬ (wordPrefix (columnSum d L) 5 ∈ emptyRoots) :=
  numeric_after_one_no_empty_parent n t hn ht d L hd hL

#print axioms P196.Direct196Nongrowth.FourEarlierEmptyRankCuts.checked_rows
#print axioms P196.Direct196Nongrowth.FourEarlierEmptyRankCuts.checked_widths
#print axioms P196.Direct196Nongrowth.FourEarlierEmptyRankCuts.checked_initials
#print axioms P196.Direct196Nongrowth.FourEarlierEmptyRankCuts.numeric_after_one_no_empty_parent
