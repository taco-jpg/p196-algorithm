import P196.Direct196Nongrowth.KSixPrefixesNongrowingLParents

open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.KSixPrefixesNongrowingLParents

set_option autoImplicit false

example
    (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t)
    (l k : Nat → Nat) (Q K : Nat)
    (hl : Canonical (orbit n (t - 1)) l Q)
    (hk : Canonical (orbit n t) k K) (hK : 5 ≤ K)
    (hWord : columnSum k K 0 = 8 ∧ columnSum k K 1 = 8 ∧
      columnSum k K 2 = 17 ∧
      ((columnSum k K 3 = 9 ∧
        (columnSum k K 4 = 10 ∨ columnSum k K 4 = 15 ∨
          columnSum k K 4 = 13 ∨ columnSum k K 4 = 17)) ∨
       (columnSum k K 3 = 14 ∧
        (columnSum k K 4 = 5 ∨ columnSum k K 4 = 7)))) :
    5 ≤ Q ∧ carry (columnSum l Q) Q = 0 ∧ Q = K ∧
      nextWidth (columnSum l Q) Q = K ∧
      (∀ a, a < K → nextColumns (columnSum l Q) Q a = columnSum k K a) ∧
      (columnSum l Q) 0 = 4 ∧ (columnSum l Q) 1 = 4 ∧ (columnSum l Q) 2 = 8 ∧
      carry (columnSum l Q) 1 = 0 ∧ carry (columnSum l Q) 2 = 0 ∧ carry (columnSum l Q) 3 = 0 ∧
      backCarry (columnSum l Q) Q 1 = 0 ∧ backCarry (columnSum l Q) Q 2 = 0 ∧ backCarry (columnSum l Q) Q 3 = 1 ∧
      ((columnSum k K 3 = 9 ∧
        (((columnSum l Q) 3 = 9 ∧ carry (columnSum l Q) 4 = 0 ∧ backCarry (columnSum l Q) Q 4 = 1 ∧ carry (columnSum l Q) 5 = 1 ∧
          ((columnSum k K 4 = 10 ∧ (columnSum l Q) 4 = 15 ∧ backCarry (columnSum l Q) Q 5 = 0) ∨
           (columnSum k K 4 = 15 ∧ (columnSum l Q) 4 = 17 ∧ backCarry (columnSum l Q) Q 5 = 1) ∨
           (columnSum k K 4 = 13 ∧ (columnSum l Q) 4 = 16 ∧ backCarry (columnSum l Q) Q 5 = 1) ∨
           (columnSum k K 4 = 17 ∧ (columnSum l Q) 4 = 18 ∧ backCarry (columnSum l Q) Q 5 = 1))) ∨
         ((columnSum l Q) 3 = 14 ∧ carry (columnSum l Q) 4 = 1 ∧ backCarry (columnSum l Q) Q 4 = 1 ∧ carry (columnSum l Q) 5 = 1 ∧
          ((columnSum k K 4 = 10 ∧ (columnSum l Q) 4 = 14 ∧ backCarry (columnSum l Q) Q 5 = 1) ∨
           (columnSum k K 4 = 15 ∧ (columnSum l Q) 4 = 17 ∧ backCarry (columnSum l Q) Q 5 = 0) ∨
           (columnSum k K 4 = 13 ∧ (columnSum l Q) 4 = 16 ∧ backCarry (columnSum l Q) Q 5 = 0) ∨
           (columnSum k K 4 = 17 ∧ (columnSum l Q) 4 = 18 ∧ backCarry (columnSum l Q) Q 5 = 0))))) ∨
       (columnSum k K 3 = 14 ∧ (columnSum l Q) 3 = 17 ∧ carry (columnSum l Q) 4 = 1 ∧
         backCarry (columnSum l Q) Q 4 = 0 ∧ carry (columnSum l Q) 5 = 0 ∧ backCarry (columnSum l Q) Q 5 = 0 ∧
         ((columnSum k K 4 = 5 ∧ (columnSum l Q) 4 = 2) ∨
          (columnSum k K 4 = 7 ∧ (columnSum l Q) 4 = 3)))) := by
  exact k_six_prefixes_nongrowing_l_parents n t hn ht l k Q K hl hk hK hWord

#print axioms k_six_prefixes_nongrowing_l_parents
