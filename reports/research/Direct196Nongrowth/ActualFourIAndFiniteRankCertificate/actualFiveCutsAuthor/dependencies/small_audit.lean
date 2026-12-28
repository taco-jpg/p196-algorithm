import P196.Direct196Nongrowth.FourEarlierRankZeroExclusion

open DecimalDigits FoldedDecimal Lychrel196
open SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

example
    (n t : Nat) (hn : 0 < n) (ht : 2 ≤ t)
    (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L) :
    wordPrefix (columnSum d L) 5 ≠ [2,5,17,14,15] := by
  exact P196.Direct196Nongrowth.FourEarlierRankZeroExclusion.numeric_after_two_ne_two_five_seventeen_fourteen_fifteen
    n t hn ht d L hd hL

#print axioms P196.Direct196Nongrowth.FourEarlierRankZeroExclusion.numeric_after_two_ne_two_five_seventeen_fourteen_fifteen
