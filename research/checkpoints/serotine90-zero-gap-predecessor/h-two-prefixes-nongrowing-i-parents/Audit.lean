import P196.Direct196Nongrowth.HTwoPrefixesNongrowingIParents

open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.HTwoPrefixesNongrowingIParents

set_option autoImplicit false

example
    (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t)
    (i h : Nat → Nat) (Q J : Nat)
    (hi : Canonical (orbit n (t - 1)) i Q)
    (hh : Canonical (orbit n t) h J) (hJ : 5 ≤ J)
    (hWord : columnSum h J 0 = 15 ∧ columnSum h J 1 = 11 ∧
      columnSum h J 2 = 9 ∧ columnSum h J 3 = 13 ∧
      (columnSum h J 4 = 5 ∨ columnSum h J 4 = 14)) :
    10 ≤ J ∧ 10 ≤ Q ∧ carry (columnSum i Q) Q = 0 ∧ Q = J ∧
      (∀ k, k < J → nextColumns (columnSum i Q) Q k = columnSum h J k) ∧
      (columnSum i Q) 0 = 7 ∧ (columnSum i Q) 1 = 15 ∧ (columnSum i Q) 2 = 14 ∧ (columnSum i Q) 3 = 6 ∧
      carry (columnSum i Q) 1 = 0 ∧ carry (columnSum i Q) 2 = 1 ∧ carry (columnSum i Q) 3 = 1 ∧
      carry (columnSum i Q) 4 = 0 ∧ carry (columnSum i Q) 5 = 0 ∧
      backCarry (columnSum i Q) Q 1 = 1 ∧ backCarry (columnSum i Q) Q 2 = 1 ∧
      backCarry (columnSum i Q) Q 3 = 0 ∧ backCarry (columnSum i Q) Q 4 = 0 ∧
      ((columnSum h J 4 = 5 ∧ (columnSum i Q) 4 = 2 ∧ backCarry (columnSum i Q) Q 5 = 1) ∨
       (columnSum h J 4 = 14 ∧ (columnSum i Q) 4 = 7 ∧ backCarry (columnSum i Q) Q 5 = 0)) := by
  exact h_two_prefixes_nongrowing_i_parents n t hn ht i h Q J hi hh hJ hWord

#print axioms h_two_prefixes_nongrowing_i_parents
