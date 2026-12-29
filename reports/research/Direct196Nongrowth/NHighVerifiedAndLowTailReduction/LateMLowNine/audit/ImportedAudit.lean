import P196.Direct196Nongrowth.M2247LowLateNongrowingNine
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

example
    (n t : Nat) (hn : 0 < n) (ht : 2 ≤ t)
    (r m : Nat → Nat) (N K : Nat)
    (hr : Canonical (orbit n (t - 1)) r N)
    (hm : Canonical (orbit n t) m K) (hK : 5 ≤ K)
    (hWord : columnSum m K 0 = 2 ∧ columnSum m K 1 = 2 ∧
      columnSum m K 2 = 4 ∧ columnSum m K 3 = 7 ∧
      (columnSum m K 4 = 7 ∨ columnSum m K 4 = 8 ∨ columnSum m K 4 = 9)) :
    (
    6 ≤ K ∧ 5 ≤ N ∧ nextWidth (columnSum r N) N = K ∧
      (∀ a, a < K → nextColumns (columnSum r N) N a = columnSum m K a) ∧
      ((carry (columnSum r N) N = 0 ∧ N = K ∧
        (columnSum r N) 0 = 1 ∧ (columnSum r N) 1 = 1 ∧ (columnSum r N) 2 = 2 ∧ (columnSum r N) 3 = 3 ∧
      carry (columnSum r N) 1 = 0 ∧ carry (columnSum r N) 2 = 0 ∧ carry (columnSum r N) 3 = 0 ∧ carry (columnSum r N) 4 = 0 ∧
      backCarry (columnSum r N) N 1 = 0 ∧ backCarry (columnSum r N) N 2 = 0 ∧ backCarry (columnSum r N) N 3 = 0 ∧
      backCarry (columnSum r N) N 4 = 1 ∧
      ((columnSum m K 4 = 7 ∧ (columnSum r N) 4 = 13 ∧ carry (columnSum r N) 5 = 1 ∧ backCarry (columnSum r N) N 5 = 1) ∨
       (columnSum m K 4 = 8 ∧ (columnSum r N) 4 = 14 ∧ carry (columnSum r N) 5 = 1 ∧ backCarry (columnSum r N) N 5 = 0) ∨
       (columnSum m K 4 = 9 ∧ (columnSum r N) 4 = 9 ∧ carry (columnSum r N) 5 = 0 ∧ backCarry (columnSum r N) N 5 = 1) ∨
       (columnSum m K 4 = 9 ∧ (columnSum r N) 4 = 14 ∧ carry (columnSum r N) 5 = 1 ∧ backCarry (columnSum r N) N 5 = 1))) ∨
       (carry (columnSum r N) N = 1 ∧ N + 1 = K ∧
        (columnSum r N) 0 = 11 ∧ carry (columnSum r N) 1 = 1 ∧
      (((columnSum r N) 1 = 0 ∧ (columnSum r N) 2 = 4 ∧ carry (columnSum r N) 2 = 0 ∧ carry (columnSum r N) 3 = 0 ∧
        backCarry (columnSum r N) N 1 = 0 ∧ backCarry (columnSum r N) N 2 = 0) ∨
       ((columnSum r N) 1 = 0 ∧ (columnSum r N) 2 = 13 ∧ carry (columnSum r N) 2 = 0 ∧ carry (columnSum r N) 3 = 1 ∧
        backCarry (columnSum r N) N 1 = 0 ∧ backCarry (columnSum r N) N 2 = 1) ∨
       ((columnSum r N) 1 = 9 ∧ (columnSum r N) 2 = 13 ∧ carry (columnSum r N) 2 = 1 ∧ carry (columnSum r N) 3 = 1 ∧
        backCarry (columnSum r N) N 1 = 1 ∧ backCarry (columnSum r N) N 2 = 1)) ∧
      (((columnSum r N) 3 = 3 ∧ carry (columnSum r N) 4 = 0 ∧ backCarry (columnSum r N) N 3 = 0) ∨
       ((columnSum r N) 3 = 12 ∧ carry (columnSum r N) 4 = 1 ∧ backCarry (columnSum r N) N 3 = 1)) ∧
      (((columnSum r N) 4 = columnSum m K 4 - 3 ∧ carry (columnSum r N) 5 = 0 ∧ backCarry (columnSum r N) N 4 = 0) ∨
       ((columnSum r N) 4 = columnSum m K 4 + 6 ∧ carry (columnSum r N) 5 = 1 ∧ backCarry (columnSum r N) N 4 = 1)) ∧
      backCarry (columnSum r N) N 5 ≤ 1))
    ) ∧
    (carry (columnSum r N) N = 0 →
      columnSum m K 4 = 9 ∧ columnSum r N 4 = 9 ∧
      carry (columnSum r N) 5 = 0 ∧ backCarry (columnSum r N) N 5 = 1 ∧
      ∃ p P, Canonical (orbit n (t - 2)) p P ∧
        5 ≤ P ∧ carry (columnSum p P) P = 1 ∧ P + 1 = N ∧
        nextWidth (columnSum p P) P = N ∧
        (∀ i, i < N → nextColumns (columnSum p P) P i = columnSum r N i) ∧
        columnSum r N 4 ≤ 11) := by
  exact P196.Direct196Nongrowth.M2247LowLateNongrowingNine.m_2247_low_late_nongrowing_nine n t hn ht r m N K hr hm hK hWord

#check P196.Direct196Nongrowth.M2247LowLateNongrowingNine.m_2247_low_late_nongrowing_nine
#print axioms P196.Direct196Nongrowth.M2247LowLateNongrowingNine.m_2247_low_late_nongrowing_nine
