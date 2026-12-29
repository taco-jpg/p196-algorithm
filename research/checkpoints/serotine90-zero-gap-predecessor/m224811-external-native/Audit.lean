import P196.Direct196Nongrowth.MTwoTwoFourEightElevenParents
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.MTwoTwoFourEightElevenParents
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (hN : 5 ≤ N)
    (h0 : nextColumns q N 0 = 2) (h1 : nextColumns q N 1 = 2)
    (h2 : nextColumns q N 2 = 4) (h3 : nextColumns q N 3 = 8)
    (h4 : nextColumns q N 4 = 11) :
    ((carry q N = 0) ∧ q 0 = 1 ∧ q 1 = 1 ∧ q 2 = 2 ∧ q 3 = 4 ∧ q 4 = 5 ∧
      carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q 3 = 0 ∧
      carry q 4 = 0 ∧ carry q 5 = 0 ∧
      backCarry q N 1 = 0 ∧ backCarry q N 2 = 0 ∧
      backCarry q N 3 = 0 ∧ backCarry q N 4 = 0 ∧
      backCarry q N 5 = 1) ∨
    ((carry q N = 1) ∧ q 0 = 11 ∧ q 1 = 9 * carry q 2 ∧
      q 2 = 4 + 9 * carry q 3 ∧ q 3 = 4 + 9 * carry q 4 ∧
      q 4 = 7 + 9 * carry q 5 ∧ carry q 1 = 1 ∧
      backCarry q N 1 = carry q 2 ∧
      backCarry q N 2 = carry q 3 ∧
      backCarry q N 3 = carry q 4 ∧
      backCarry q N 4 = carry q 5 ∧
      carry q 2 ≤ carry q 3 ∧ carry q 2 ≤ 1 ∧
      carry q 3 ≤ 1 ∧ carry q 4 ≤ 1 ∧ carry q 5 ≤ 1 ∧
      backCarry q N 5 ≤ 1) :=
  m_224811_predecessor_profiles q N hq hN h0 h1 h2 h3 h4

example
    (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t)
    (p m : Nat → Nat) (P M : Nat)
    (hp : Canonical (orbit n (t - 1)) p P)
    (hm : Canonical (orbit n t) m M) (hM : 5 ≤ M)
    (hWord : columnSum m M 0 = 2 ∧ columnSum m M 1 = 2 ∧
      columnSum m M 2 = 4 ∧ columnSum m M 3 = 8 ∧ columnSum m M 4 = 11) :
    9 ≤ M ∧ 8 ≤ P ∧ nextWidth (columnSum p P) P = M ∧
      (∀ i, i < M → nextColumns (columnSum p P) P i = columnSum m M i) ∧
      (((carry (columnSum p P) P = 0) ∧ P = M ∧ (columnSum p P) 0 = 1 ∧ (columnSum p P) 1 = 1 ∧ (columnSum p P) 2 = 2 ∧ (columnSum p P) 3 = 4 ∧ (columnSum p P) 4 = 5 ∧
      carry (columnSum p P) 1 = 0 ∧ carry (columnSum p P) 2 = 0 ∧ carry (columnSum p P) 3 = 0 ∧
      carry (columnSum p P) 4 = 0 ∧ carry (columnSum p P) 5 = 0 ∧
      backCarry (columnSum p P) P 1 = 0 ∧ backCarry (columnSum p P) P 2 = 0 ∧
      backCarry (columnSum p P) P 3 = 0 ∧ backCarry (columnSum p P) P 4 = 0 ∧
      backCarry (columnSum p P) P 5 = 1) ∨
       ((carry (columnSum p P) P = 1) ∧ P + 1 = M ∧ (columnSum p P) 0 = 11 ∧ (columnSum p P) 1 = 9 * carry (columnSum p P) 2 ∧
      (columnSum p P) 2 = 4 + 9 * carry (columnSum p P) 3 ∧ (columnSum p P) 3 = 4 + 9 * carry (columnSum p P) 4 ∧
      (columnSum p P) 4 = 7 + 9 * carry (columnSum p P) 5 ∧ carry (columnSum p P) 1 = 1 ∧
      backCarry (columnSum p P) P 1 = carry (columnSum p P) 2 ∧
      backCarry (columnSum p P) P 2 = carry (columnSum p P) 3 ∧
      backCarry (columnSum p P) P 3 = carry (columnSum p P) 4 ∧
      backCarry (columnSum p P) P 4 = carry (columnSum p P) 5 ∧
      carry (columnSum p P) 2 ≤ carry (columnSum p P) 3 ∧ carry (columnSum p P) 2 ≤ 1 ∧
      carry (columnSum p P) 3 ≤ 1 ∧ carry (columnSum p P) 4 ≤ 1 ∧ carry (columnSum p P) 5 ≤ 1 ∧
      backCarry (columnSum p P) P 5 ≤ 1)) :=
  m_224811_same_predecessor n t hn ht p m P M hp hm hM hWord

#print axioms m_224811_predecessor_profiles
#print axioms m_224811_same_predecessor
