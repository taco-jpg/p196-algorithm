import P196.Direct196Nongrowth.EPrefixFiveSurvivingFParents

open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
open SevenColumnProjection
open P196.Direct196Nongrowth.EPrefixFiveSurvivingFParents

set_option autoImplicit false

example
    (n t : Nat) (hn : 0 < n) (ht : 11 ≤ t)
    (f e : Nat → Nat) (M L : Nat)
    (hf : Canonical (orbit n (t - 1)) f M)
    (he : Canonical (orbit n t) e L) (hL : 5 ≤ L)
    (hWord : columnSum e L 0 = 3 ∧ columnSum e L 1 = 10 ∧
      columnSum e L 2 = 11 ∧ columnSum e L 3 = 14 ∧
      (columnSum e L 4 = 8 ∨ columnSum e L 4 = 4 ∨
       columnSum e L 4 = 9 ∨ columnSum e L 4 = 6)) :
    (8 ≤ M ∧ carry (columnSum f M) M = 1 ∧ L = M + 1 ∧
      (∀ i, i < L → nextColumns (columnSum f M) M i = columnSum e L i) ∧
      (columnSum f M) 0 = 12 ∧ (columnSum f M) 2 = 4 ∧ (columnSum f M) 3 = 9 ∧
      carry (columnSum f M) 1 = 1 ∧ carry (columnSum f M) 3 = 0 ∧ carry (columnSum f M) 4 = 0 ∧
      backCarry (columnSum f M) M 2 = 0 ∧ backCarry (columnSum f M) M 3 = 1 ∧
      backCarry (columnSum f M) M 4 = 1 ∧ backCarry (columnSum f M) M 5 ≤ 1 ∧
      (((columnSum f M) 1 = 7 ∧ carry (columnSum f M) 2 = 0 ∧ backCarry (columnSum f M) M 1 = 0) ∨
       ((columnSum f M) 1 = 16 ∧ carry (columnSum f M) 2 = 1 ∧ backCarry (columnSum f M) M 1 = 1)) ∧
      ((columnSum e L 4 = 8 ∧ (columnSum f M) 4 = 18 ∧ carry (columnSum f M) 5 = 1) ∨
       (columnSum e L 4 = 4 ∧ (columnSum f M) 4 = 14 ∧ carry (columnSum f M) 5 = 1) ∨
       (columnSum e L 4 = 9 ∧ (columnSum f M) 4 = 9 ∧ carry (columnSum f M) 5 = 0 ∧
         backCarry (columnSum f M) M 5 = 1) ∨
       (columnSum e L 4 = 6 ∧ (columnSum f M) 4 = 16 ∧ carry (columnSum f M) 5 = 1))) ∧
    ((((columnSum f M) 1 = 7 ∧ carry (columnSum f M) 2 = 0 ∧ backCarry (columnSum f M) M 1 = 0) ∧
      ((columnSum e L 4 = 8 ∧ (columnSum f M) 4 = 18 ∧ carry (columnSum f M) 5 = 1) ∨
       (columnSum e L 4 = 4 ∧ (columnSum f M) 4 = 14 ∧ carry (columnSum f M) 5 = 1) ∨
       (columnSum e L 4 = 9 ∧ (columnSum f M) 4 = 9 ∧ carry (columnSum f M) 5 = 0 ∧
         backCarry (columnSum f M) M 5 = 1) ∨
       (columnSum e L 4 = 6 ∧ (columnSum f M) 4 = 16 ∧ carry (columnSum f M) 5 = 1))) ∨
     (((columnSum f M) 1 = 16 ∧ carry (columnSum f M) 2 = 1 ∧ backCarry (columnSum f M) M 1 = 1) ∧
      columnSum e L 4 = 9 ∧ (columnSum f M) 4 = 9 ∧ carry (columnSum f M) 5 = 0 ∧
        backCarry (columnSum f M) M 5 = 1)) :=
  e_prefix_five_surviving_f_parents n t hn ht f e M L hf he hL hWord

#print axioms P196.Direct196Nongrowth.EPrefixFiveSurvivingFParents.e_prefix_five_surviving_f_parents
