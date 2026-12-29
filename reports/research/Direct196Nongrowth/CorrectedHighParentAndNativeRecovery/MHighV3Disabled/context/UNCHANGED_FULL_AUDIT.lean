import P196.Direct196Nongrowth.MTwoTwoFourFourHighParents

open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.MTwoTwoFourFourHighParents
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (hN : 5 ≤ N)
    (hWord : nextColumns q N 0 = 2 ∧ nextColumns q N 1 = 2 ∧
      nextColumns q N 2 = 4 ∧ nextColumns q N 3 = 4 ∧
      (nextColumns q N 4 = 17 ∨ nextColumns q N 4 = 18)) :
    carry q N = 0 ∧
      q 0 = 1 ∧ q 1 = 1 ∧ q 2 = 2 ∧ q 3 = 2 ∧
      carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q 3 = 0 ∧
      carry q 4 = 0 ∧ carry q 5 = 0 ∧
      backCarry q N 1 = 0 ∧ backCarry q N 2 = 0 ∧
      backCarry q N 3 = 0 ∧ backCarry q N 4 = 0 ∧
      ((nextColumns q N 4 = 17 ∧ q 4 = 8 ∧ backCarry q N 5 = 1) ∨
       (nextColumns q N 4 = 18 ∧ q 4 = 9 ∧ backCarry q N 5 = 0)) :=
  m_two_two_four_four_high_profile q N hq hN hWord

example (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t)
    (a m : Nat → Nat) (N M : Nat)
    (ha : Canonical (orbit n (t - 1)) a N)
    (hm : Canonical (orbit n t) m M) (hM : 5 ≤ M)
    (hWord : columnSum m M 0 = 2 ∧ columnSum m M 1 = 2 ∧
      columnSum m M 2 = 4 ∧ columnSum m M 3 = 4 ∧
      (columnSum m M 4 = 17 ∨ columnSum m M 4 = 18)) :
    9 ≤ M ∧ 9 ≤ N ∧ carry (columnSum a N) N = 0 ∧ N = M ∧
      nextWidth (columnSum a N) N = M ∧
      (∀ i, i < M → nextColumns (columnSum a N) N i = columnSum m M i) ∧
      columnSum a N 0 = 1 ∧ columnSum a N 1 = 1 ∧
      columnSum a N 2 = 2 ∧ columnSum a N 3 = 2 ∧
      carry (columnSum a N) 1 = 0 ∧ carry (columnSum a N) 2 = 0 ∧
      carry (columnSum a N) 3 = 0 ∧ carry (columnSum a N) 4 = 0 ∧
      carry (columnSum a N) 5 = 0 ∧
      backCarry (columnSum a N) N 1 = 0 ∧ backCarry (columnSum a N) N 2 = 0 ∧
      backCarry (columnSum a N) N 3 = 0 ∧ backCarry (columnSum a N) N 4 = 0 ∧
      ((columnSum m M 4 = 17 ∧ columnSum a N 4 = 8 ∧ backCarry (columnSum a N) N 5 = 1) ∨
       (columnSum m M 4 = 18 ∧ columnSum a N 4 = 9 ∧ backCarry (columnSum a N) N 5 = 0)) :=
  m_two_two_four_four_high_parents n t hn ht a m N M ha hm hM hWord

#print axioms P196.Direct196Nongrowth.MTwoTwoFourFourHighParents.m_two_two_four_four_high_profile
#print axioms P196.Direct196Nongrowth.MTwoTwoFourFourHighParents.m_two_two_four_four_high_parents
