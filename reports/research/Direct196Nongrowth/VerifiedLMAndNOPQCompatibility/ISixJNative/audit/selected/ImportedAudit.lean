import P196.Direct196Nongrowth.ITwoPrefixesSixJParents

open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.ITwoPrefixesSixJParents

set_option autoImplicit false

example
    (n t : Nat) (hn : 0 < n) (ht : 6 ≤ t)
    (j i : Nat → Nat) (J K : Nat)
    (hj : Canonical (orbit n (t - 1)) j J)
    (hi : Canonical (orbit n t) i K) (hK : 5 ≤ K)
    (hWord : columnSum i K 0 = 7 ∧ columnSum i K 1 = 15 ∧
      columnSum i K 2 = 14 ∧ columnSum i K 3 = 6 ∧
      (columnSum i K 4 = 2 ∨ columnSum i K 4 = 7)) :
    (9 ≤ K ∧ 8 ≤ J ∧
      nextWidth (columnSum j J) J = K ∧
      (∀ k, k < K → nextColumns (columnSum j J) J k = columnSum i K k) ∧
      backCarry (columnSum j J) J 5 ≤ 1 ∧
      ((carry (columnSum j J) J = 0 ∧ J = K ∧
        ((columnSum j J) 0 = 3 ∧ (columnSum j J) 1 = 17 ∧ (columnSum j J) 2 = 16 ∧ (columnSum j J) 3 = 12 ∧
      carry (columnSum j J) 1 = 0 ∧ carry (columnSum j J) 2 = 1 ∧ carry (columnSum j J) 3 = 1 ∧
      carry (columnSum j J) 4 = 1 ∧ carry (columnSum j J) 5 = 1 ∧
      backCarry (columnSum j J) J 1 = 1 ∧ backCarry (columnSum j J) J 2 = 1 ∧
      backCarry (columnSum j J) J 3 = 1 ∧ backCarry (columnSum j J) J 4 = 1 ∧
      ((columnSum i K 4 = 2 ∧ (columnSum j J) 4 = 10 ∧ backCarry (columnSum j J) J 5 = 1) ∨
       (columnSum i K 4 = 7 ∧ (columnSum j J) 4 = 13 ∧ backCarry (columnSum j J) J 5 = 0)))) ∨
       (carry (columnSum j J) J = 1 ∧ K = J + 1 ∧
        ((columnSum j J) 0 = 16 ∧ carry (columnSum j J) 1 = 1 ∧
      (((columnSum j J) 1 = 8 ∧ carry (columnSum j J) 2 = 0 ∧ backCarry (columnSum j J) J 1 = 0) ∨
       ((columnSum j J) 1 = 17 ∧ carry (columnSum j J) 2 = 1 ∧ backCarry (columnSum j J) J 1 = 1)) ∧
      (((((columnSum j J) 2 = 6 ∧ carry (columnSum j J) 3 = 0 ∧ backCarry (columnSum j J) J 2 = 0) ∨
         ((columnSum j J) 2 = 15 ∧ carry (columnSum j J) 3 = 1 ∧ backCarry (columnSum j J) J 2 = 1)) ∧
        (columnSum j J) 3 = 0 ∧ carry (columnSum j J) 4 = 0 ∧ backCarry (columnSum j J) J 3 = 0 ∧
        ((columnSum i K 4 = 2 ∧
          (((columnSum j J) 4 = 2 ∧ carry (columnSum j J) 5 = 0 ∧ backCarry (columnSum j J) J 4 = 0) ∨
           ((columnSum j J) 4 = 11 ∧ carry (columnSum j J) 5 = 1 ∧ backCarry (columnSum j J) J 4 = 1))) ∨
        (columnSum i K 4 = 7 ∧
          (((columnSum j J) 4 = 7 ∧ carry (columnSum j J) 5 = 0 ∧ backCarry (columnSum j J) J 4 = 0) ∨
           ((columnSum j J) 4 = 16 ∧ carry (columnSum j J) 5 = 1 ∧ backCarry (columnSum j J) J 4 = 1))))) ∨
       ((columnSum j J) 2 = 15 ∧ carry (columnSum j J) 3 = 1 ∧ backCarry (columnSum j J) J 2 = 1 ∧
        (columnSum j J) 3 = 9 ∧ carry (columnSum j J) 4 = 1 ∧ backCarry (columnSum j J) J 3 = 1 ∧
        backCarry (columnSum j J) J 4 = 1 ∧ carry (columnSum j J) 5 = 1 ∧
        ((columnSum i K 4 = 2 ∧ (columnSum j J) 4 = 11) ∨ (columnSum i K 4 = 7 ∧ (columnSum j J) 4 = 16)))))))) ∧
    carry (columnSum j J) J = 1 ∧ K = J + 1 ∧
      columnSum j J 0 = 16 ∧ columnSum j J 1 = 17 ∧ columnSum j J 2 = 15 ∧
      carry (columnSum j J) 1 = 1 ∧ carry (columnSum j J) 2 = 1 ∧
      carry (columnSum j J) 3 = 1 ∧
      backCarry (columnSum j J) J 1 = 1 ∧ backCarry (columnSum j J) J 2 = 1 ∧
      (((columnSum j J 3 = 0 ∧ carry (columnSum j J) 4 = 0 ∧
          backCarry (columnSum j J) J 3 = 0 ∧
          ((columnSum i K 4 = 2 ∧
            ((columnSum j J 4 = 2 ∧ carry (columnSum j J) 5 = 0 ∧
               backCarry (columnSum j J) J 4 = 0) ∨
             (columnSum j J 4 = 11 ∧ carry (columnSum j J) 5 = 1 ∧
               backCarry (columnSum j J) J 4 = 1))) ∨
           (columnSum i K 4 = 7 ∧
            ((columnSum j J 4 = 7 ∧ carry (columnSum j J) 5 = 0 ∧
               backCarry (columnSum j J) J 4 = 0) ∨
             (columnSum j J 4 = 16 ∧ carry (columnSum j J) 5 = 1 ∧
               backCarry (columnSum j J) J 4 = 1))))) ∨
        (columnSum j J 3 = 9 ∧ carry (columnSum j J) 4 = 1 ∧
          backCarry (columnSum j J) J 3 = 1 ∧
          backCarry (columnSum j J) J 4 = 1 ∧ carry (columnSum j J) 5 = 1 ∧
          ((columnSum i K 4 = 2 ∧ columnSum j J 4 = 11) ∨
           (columnSum i K 4 = 7 ∧ columnSum j J 4 = 16))))) ∧
      backCarry (columnSum j J) J 5 ≤ 1 := by
  exact i_two_prefixes_six_j_parents n t hn ht j i J K hj hi hK hWord

#print axioms i_two_prefixes_six_j_parents
