import P196.Direct196Nongrowth.SymbolicCyclePrecedingPrefixThreeParents

open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196
open P196.Direct196Nongrowth.SymbolicCyclePrecedingPrefixThreeParents
set_option autoImplicit false

example
    (n t : Nat) (hn : 0 < n) (ht : 5 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L)
    (hWord : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4] = [1,7,11,5,0]) :
    ∃ b K, Canonical (orbit n (t - 1)) b K ∧ 8 ≤ K ∧
      carry (columnSum b K) K = 1 ∧ L = K + 1 ∧
      (∀ i, i < L → nextColumns (columnSum b K) K i = columnSum d L i) ∧
      ([columnSum b K 0,columnSum b K 1,columnSum b K 2,
        columnSum b K 3,columnSum b K 4] = [10,6,14,0,0] ∨
       [columnSum b K 0,columnSum b K 1,columnSum b K 2,
        columnSum b K 3,columnSum b K 4] = [10,6,14,9,9] ∨
       [columnSum b K 0,columnSum b K 1,columnSum b K 2,
        columnSum b K 3,columnSum b K 4] = [10,15,14,9,9]) :=
  numeric_one_seven_eleven_five_zero_three_parents n t hn ht d L hd hL hWord

#print axioms P196.Direct196Nongrowth.SymbolicCyclePrecedingPrefixThreeParents.numeric_one_seven_eleven_five_zero_three_parents
