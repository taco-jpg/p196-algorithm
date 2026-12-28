import P196.Direct196Nongrowth.CyclePrecedingPrefixThreeParents
open DecimalDigits FoldedDecimal Lychrel196 SevenColumnProjection

example
    (n t : Nat) (hn : 0 < n) (ht : 5 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L)
    (hWord : wordPrefix (columnSum d L) 5 = [1,7,11,5,0]) :
    ∃ b K, Canonical (orbit n (t - 1)) b K ∧ 8 ≤ K ∧
      carry (columnSum b K) K = 1 ∧ L = K + 1 ∧
      (∀ i, i < L → nextColumns (columnSum b K) K i = columnSum d L i) ∧
      (wordPrefix (columnSum b K) 5 = [10,6,14,0,0] ∨
       wordPrefix (columnSum b K) 5 = [10,6,14,9,9] ∨
       wordPrefix (columnSum b K) 5 = [10,15,14,9,9]) :=
  P196.Direct196Nongrowth.CyclePrecedingPrefixThreeParents.numeric_one_seven_eleven_five_zero_three_parents
    n t hn ht d L hd hL hWord

#print axioms P196.Direct196Nongrowth.CyclePrecedingPrefixThreeParents.numeric_one_seven_eleven_five_zero_three_parents
