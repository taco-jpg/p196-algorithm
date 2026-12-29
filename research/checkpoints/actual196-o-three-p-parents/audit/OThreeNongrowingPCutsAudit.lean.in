import P196.Direct196Nongrowth.OThreeNongrowingPCuts

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalZeroGap SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

open P196.Direct196Nongrowth.OThreeNongrowingPCuts

example :
    CheckedRows rankTree SevenColumn.prefixPredecessors := by
  exact P196.Direct196Nongrowth.OThreeNongrowingPCuts.checked_rows

#print axioms P196.Direct196Nongrowth.OThreeNongrowingPCuts.checked_rows

example :
    rankTree.All (fun w _r => w.length = 5 ∧
      P196.Direct196Nongrowth.EarlierFiveAncestryCuts.shortWidthConflict w = true) := by
  exact P196.Direct196Nongrowth.OThreeNongrowingPCuts.checked_widths

#print axioms P196.Direct196Nongrowth.OThreeNongrowingPCuts.checked_widths

example :
    lookup P196.Direct196Nongrowth.OElevenSavedRankCuts.rankTree [5,0,1,0,4] = some 2 ∧
    lookup rankTree [5,0,1,0,8] = some 2 ∧
    lookup rankTree [5,0,1,0,9] = some 2 := by
  exact P196.Direct196Nongrowth.OThreeNongrowingPCuts.lookup_p_roots

#print axioms P196.Direct196Nongrowth.OThreeNongrowingPCuts.lookup_p_roots

example
    (n t : Nat) (hn : 0 < n) (ht : 3 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L) :
    ¬ (wordPrefix (columnSum d L) 5 = [5,0,1,0,4] ∨
       wordPrefix (columnSum d L) 5 = [5,0,1,0,8] ∨
       wordPrefix (columnSum d L) 5 = [5,0,1,0,9]) := by
  exact P196.Direct196Nongrowth.OThreeNongrowingPCuts.numeric_after_three_no_p_five_zero_one n t hn ht d L hd hL

#print axioms P196.Direct196Nongrowth.OThreeNongrowingPCuts.numeric_after_three_no_p_five_zero_one

