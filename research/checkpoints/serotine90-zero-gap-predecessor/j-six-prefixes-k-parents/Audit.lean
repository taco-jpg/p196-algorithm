import P196.Direct196Nongrowth.JSixPrefixesNongrowingKParents

open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.JSixPrefixesNongrowingKParents

set_option autoImplicit false

example
    (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t)
    (k j : Nat → Nat) (Q J : Nat)
    (hk : Canonical (orbit n (t - 1)) k Q)
    (hj : Canonical (orbit n t) j J) (hJ : 5 ≤ J)
    (hWord : columnSum j J 0 = 16 ∧ columnSum j J 1 = 17 ∧
      columnSum j J 2 = 15 ∧
      ((columnSum j J 3 = 0 ∧
        (columnSum j J 4 = 2 ∨ columnSum j J 4 = 11 ∨
          columnSum j J 4 = 7 ∨ columnSum j J 4 = 16)) ∨
       (columnSum j J 3 = 9 ∧
        (columnSum j J 4 = 11 ∨ columnSum j J 4 = 16)))) :
    5 ≤ Q ∧ carry (columnSum k Q) Q = 0 ∧ Q = J ∧
      nextWidth (columnSum k Q) Q = J ∧
      (∀ a, a < J → nextColumns (columnSum k Q) Q a = columnSum j J a) ∧
      (columnSum k Q) 0 = 8 ∧ (columnSum k Q) 1 = 8 ∧ (columnSum k Q) 2 = 17 ∧
      carry (columnSum k Q) 1 = 0 ∧ carry (columnSum k Q) 2 = 0 ∧ carry (columnSum k Q) 3 = 1 ∧ carry (columnSum k Q) 4 = 1 ∧
      backCarry (columnSum k Q) Q 1 = 0 ∧ backCarry (columnSum k Q) Q 2 = 1 ∧ backCarry (columnSum k Q) Q 3 = 1 ∧
      ((columnSum j J 3 = 0 ∧ (columnSum k Q) 3 = 9 ∧ backCarry (columnSum k Q) Q 4 = 1 ∧
         carry (columnSum k Q) 5 = 1 ∧
         ((columnSum j J 4 = 2 ∧ (columnSum k Q) 4 = 10 ∧ backCarry (columnSum k Q) Q 5 = 1) ∨
          (columnSum j J 4 = 11 ∧ (columnSum k Q) 4 = 15 ∧ backCarry (columnSum k Q) Q 5 = 0) ∨
          (columnSum j J 4 = 7 ∧ (columnSum k Q) 4 = 13 ∧ backCarry (columnSum k Q) Q 5 = 0) ∨
          (columnSum j J 4 = 16 ∧ (columnSum k Q) 4 = 17 ∧ backCarry (columnSum k Q) Q 5 = 1))) ∨
       (columnSum j J 3 = 9 ∧ (columnSum k Q) 3 = 14 ∧ backCarry (columnSum k Q) Q 4 = 0 ∧
         carry (columnSum k Q) 5 = 0 ∧
         ((columnSum j J 4 = 11 ∧ (columnSum k Q) 4 = 5 ∧ backCarry (columnSum k Q) Q 5 = 0) ∨
          (columnSum j J 4 = 16 ∧ (columnSum k Q) 4 = 7 ∧ backCarry (columnSum k Q) Q 5 = 1)))) := by
  exact j_six_prefixes_nongrowing_k_parents n t hn ht k j Q J hk hj hJ hWord

#print axioms j_six_prefixes_nongrowing_k_parents
