import P196.Direct196Nongrowth.CycleClosingPrefixActualExclusion
open DecimalDigits FoldedDecimal Lychrel196 SevenColumnProjection

example
    (n t : Nat) (hn : 0 < n) (ht : 4 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L)
    (hWord : wordPrefix (columnSum d L) 5 = [10,15,5,0,0]) : False :=
  P196.Direct196Nongrowth.CycleClosingPrefixActualExclusion.numeric_no_ten_fifteen_five_zero_zero
    n t hn ht d L hd hL hWord

#print axioms P196.Direct196Nongrowth.CycleClosingPrefixActualExclusion.numeric_no_ten_fifteen_five_zero_zero
