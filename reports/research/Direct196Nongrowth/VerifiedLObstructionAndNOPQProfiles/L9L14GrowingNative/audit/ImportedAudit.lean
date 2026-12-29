import P196.Direct196Nongrowth.LEightPrefixesGrowingMParents

open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.LEightPrefixesGrowingMParents

set_option autoImplicit false
set_option Elab.async false

/- Full imported interfaces: raw6 bound, raw6 classification, canonical12, regression0.
   These examples and axiom queries are source-only until the native owner compiles them. -/

example (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (hN : 5 ≤ N)
    (hGrow : carry q N = 1)
    (hWord : nextColumns q N 0 = 4 ∧ nextColumns q N 1 = 4 ∧
      nextColumns q N 2 = 8 ∧ nextColumns q N 3 = 9) :
    nextColumns q N 4 ≤ 11 := by
  exact growing_l_4489_fifth_le_eleven q N hq hN hGrow hWord

example (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (hN : 5 ≤ N)
    (hGrow : carry q N = 1)
    (hWord : nextColumns q N 0 = 4 ∧ nextColumns q N 1 = 4 ∧
      nextColumns q N 2 = 8 ∧
      ((nextColumns q N 3 = 9 ∧
        (nextColumns q N 4 = 15 ∨ nextColumns q N 4 = 17 ∨
          nextColumns q N 4 = 16 ∨ nextColumns q N 4 = 18)) ∨
       (nextColumns q N 3 = 14 ∧
        (nextColumns q N 4 = 14 ∨ nextColumns q N 4 = 17 ∨
          nextColumns q N 4 = 16 ∨ nextColumns q N 4 = 18)))) :
    q 0 = 13 ∧ carry q 1 = 1 ∧
      ((q 1 = 0 ∧ q 2 = 8 ∧ carry q 2 = 0 ∧ carry q 3 = 0 ∧
        backCarry q N 1 = 0 ∧ backCarry q N 2 = 0) ∨
       (q 1 = 0 ∧ q 2 = 17 ∧ carry q 2 = 0 ∧ carry q 3 = 1 ∧
        backCarry q N 1 = 0 ∧ backCarry q N 2 = 1) ∨
       (q 1 = 9 ∧ q 2 = 17 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
        backCarry q N 1 = 1 ∧ backCarry q N 2 = 1)) ∧
      nextColumns q N 3 = 14 ∧
      ((nextColumns q N 4 = 14 ∧
        ((q 3 = 6 ∧ carry q 4 = 0 ∧ backCarry q N 3 = 0) ∨
         (q 3 = 15 ∧ carry q 4 = 1 ∧ backCarry q N 3 = 1)) ∧
        ((q 4 = 8 ∧ carry q 5 = 0 ∧ backCarry q N 4 = 0) ∨
         (q 4 = 17 ∧ carry q 5 = 1 ∧ backCarry q N 4 = 1)) ∧
        backCarry q N 5 ≤ 1) ∨
       (nextColumns q N 4 = 16 ∧ q 3 = 6 ∧ q 4 = 9 ∧
        carry q 4 = 0 ∧ carry q 5 = 0 ∧ backCarry q N 3 = 0 ∧
        backCarry q N 4 = 1 ∧ backCarry q N 5 = 1)) := by
  exact l_eight_growing_m_ports q N hq hN hGrow hWord

example (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t)
    (m l : Nat → Nat) (Q K : Nat)
    (hm : Canonical (orbit n (t - 1)) m Q)
    (hl : Canonical (orbit n t) l K) (hK : 5 ≤ K)
    (hWord : columnSum l K 0 = 4 ∧ columnSum l K 1 = 4 ∧
      columnSum l K 2 = 8 ∧
      ((columnSum l K 3 = 9 ∧
        (columnSum l K 4 = 15 ∨ columnSum l K 4 = 17 ∨
          columnSum l K 4 = 16 ∨ columnSum l K 4 = 18)) ∨
       (columnSum l K 3 = 14 ∧
        (columnSum l K 4 = 14 ∨ columnSum l K 4 = 17 ∨
          columnSum l K 4 = 16 ∨ columnSum l K 4 = 18)))) :
    6 ≤ K ∧ 5 ≤ Q ∧ nextWidth (columnSum m Q) Q = K ∧
      (∀ a, a < K → nextColumns (columnSum m Q) Q a = columnSum l K a) ∧
      (carry (columnSum m Q) Q = 1 →
        Q + 1 = K ∧
        (columnSum m Q) 0 = 13 ∧ carry (columnSum m Q) 1 = 1 ∧
      (((columnSum m Q) 1 = 0 ∧ (columnSum m Q) 2 = 8 ∧ carry (columnSum m Q) 2 = 0 ∧ carry (columnSum m Q) 3 = 0 ∧
        backCarry (columnSum m Q) Q 1 = 0 ∧ backCarry (columnSum m Q) Q 2 = 0) ∨
       ((columnSum m Q) 1 = 0 ∧ (columnSum m Q) 2 = 17 ∧ carry (columnSum m Q) 2 = 0 ∧ carry (columnSum m Q) 3 = 1 ∧
        backCarry (columnSum m Q) Q 1 = 0 ∧ backCarry (columnSum m Q) Q 2 = 1) ∨
       ((columnSum m Q) 1 = 9 ∧ (columnSum m Q) 2 = 17 ∧ carry (columnSum m Q) 2 = 1 ∧ carry (columnSum m Q) 3 = 1 ∧
        backCarry (columnSum m Q) Q 1 = 1 ∧ backCarry (columnSum m Q) Q 2 = 1)) ∧
      columnSum l K 3 = 14 ∧
      ((columnSum l K 4 = 14 ∧
        (((columnSum m Q) 3 = 6 ∧ carry (columnSum m Q) 4 = 0 ∧ backCarry (columnSum m Q) Q 3 = 0) ∨
         ((columnSum m Q) 3 = 15 ∧ carry (columnSum m Q) 4 = 1 ∧ backCarry (columnSum m Q) Q 3 = 1)) ∧
        (((columnSum m Q) 4 = 8 ∧ carry (columnSum m Q) 5 = 0 ∧ backCarry (columnSum m Q) Q 4 = 0) ∨
         ((columnSum m Q) 4 = 17 ∧ carry (columnSum m Q) 5 = 1 ∧ backCarry (columnSum m Q) Q 4 = 1)) ∧
        backCarry (columnSum m Q) Q 5 ≤ 1) ∨
       (columnSum l K 4 = 16 ∧ (columnSum m Q) 3 = 6 ∧ (columnSum m Q) 4 = 9 ∧
        carry (columnSum m Q) 4 = 0 ∧ carry (columnSum m Q) 5 = 0 ∧ backCarry (columnSum m Q) Q 3 = 0 ∧
        backCarry (columnSum m Q) Q 4 = 1 ∧ backCarry (columnSum m Q) Q 5 = 1))) := by
  exact l_eight_prefixes_growing_m_parents n t hn ht m l Q K hm hl hK hWord

example  :
    let q : Nat → Nat := fun i =>
      match i with
      | 0 => 13 | 1 => 0 | 2 => 8 | 3 => 6 | 4 => 8
      | 5 => 8 | 6 => 6 | 7 => 8 | 8 => 0 | 9 => 13 | _ => 0
    Admissible 10 q ∧ carry q 10 = 1 ∧ q 1 = 0 ∧
      nextColumns q 10 0 = 4 ∧ nextColumns q 10 1 = 4 ∧
      nextColumns q 10 2 = 8 ∧ nextColumns q 10 3 = 14 ∧
      nextColumns q 10 4 = 14 := by
  exact growing_zero_second_regression

#print axioms P196.Direct196Nongrowth.LEightPrefixesGrowingMParents.growing_l_4489_fifth_le_eleven
#print axioms P196.Direct196Nongrowth.LEightPrefixesGrowingMParents.l_eight_growing_m_ports
#print axioms P196.Direct196Nongrowth.LEightPrefixesGrowingMParents.l_eight_prefixes_growing_m_parents
#print axioms P196.Direct196Nongrowth.LEightPrefixesGrowingMParents.growing_zero_second_regression
