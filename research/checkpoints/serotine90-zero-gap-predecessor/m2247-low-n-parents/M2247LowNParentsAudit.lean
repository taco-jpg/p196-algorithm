import P196.Direct196Nongrowth.M2247LowNParents

open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.M2247LowNParents

set_option autoImplicit false
set_option Elab.async false

/- Full imported raw5 and canonical12 interfaces; not yet compiled. -/

example (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (hN : 5 ≤ N)
    (hWord : nextColumns q N 0 = 2 ∧ nextColumns q N 1 = 2 ∧
      nextColumns q N 2 = 4 ∧ nextColumns q N 3 = 7 ∧
      (nextColumns q N 4 = 7 ∨ nextColumns q N 4 = 8 ∨ nextColumns q N 4 = 9)) :
    (carry q N = 0 ∧ q 0 = 1 ∧ q 1 = 1 ∧ q 2 = 2 ∧ q 3 = 3 ∧
      carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q 3 = 0 ∧ carry q 4 = 0 ∧
      backCarry q N 1 = 0 ∧ backCarry q N 2 = 0 ∧ backCarry q N 3 = 0 ∧
      backCarry q N 4 = 1 ∧
      ((nextColumns q N 4 = 7 ∧ q 4 = 13 ∧ carry q 5 = 1 ∧ backCarry q N 5 = 1) ∨
       (nextColumns q N 4 = 8 ∧ q 4 = 14 ∧ carry q 5 = 1 ∧ backCarry q N 5 = 0) ∨
       (nextColumns q N 4 = 9 ∧ q 4 = 9 ∧ carry q 5 = 0 ∧ backCarry q N 5 = 1) ∨
       (nextColumns q N 4 = 9 ∧ q 4 = 14 ∧ carry q 5 = 1 ∧ backCarry q N 5 = 1))) ∨
      (carry q N = 1 ∧ q 0 = 11 ∧ carry q 1 = 1 ∧
      ((q 1 = 0 ∧ q 2 = 4 ∧ carry q 2 = 0 ∧ carry q 3 = 0 ∧
        backCarry q N 1 = 0 ∧ backCarry q N 2 = 0) ∨
       (q 1 = 0 ∧ q 2 = 13 ∧ carry q 2 = 0 ∧ carry q 3 = 1 ∧
        backCarry q N 1 = 0 ∧ backCarry q N 2 = 1) ∨
       (q 1 = 9 ∧ q 2 = 13 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
        backCarry q N 1 = 1 ∧ backCarry q N 2 = 1)) ∧
      ((q 3 = 3 ∧ carry q 4 = 0 ∧ backCarry q N 3 = 0) ∨
       (q 3 = 12 ∧ carry q 4 = 1 ∧ backCarry q N 3 = 1)) ∧
      ((q 4 = nextColumns q N 4 - 3 ∧ carry q 5 = 0 ∧ backCarry q N 4 = 0) ∨
       (q 4 = nextColumns q N 4 + 6 ∧ carry q 5 = 1 ∧ backCarry q N 4 = 1)) ∧
      backCarry q N 5 ≤ 1) := by
  exact m_2247_low_n_ports q N hq hN hWord

example (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t)
    (r m : Nat → Nat) (N K : Nat)
    (hr : Canonical (orbit n (t - 1)) r N)
    (hm : Canonical (orbit n t) m K) (hK : 5 ≤ K)
    (hWord : columnSum m K 0 = 2 ∧ columnSum m K 1 = 2 ∧
      columnSum m K 2 = 4 ∧ columnSum m K 3 = 7 ∧
      (columnSum m K 4 = 7 ∨ columnSum m K 4 = 8 ∨ columnSum m K 4 = 9)) :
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
      backCarry (columnSum r N) N 5 ≤ 1)) := by
  exact m_2247_low_n_parents n t hn ht r m N K hr hm hK hWord

#print axioms P196.Direct196Nongrowth.M2247LowNParents.m_2247_low_n_ports
#print axioms P196.Direct196Nongrowth.M2247LowNParents.m_2247_low_n_parents
