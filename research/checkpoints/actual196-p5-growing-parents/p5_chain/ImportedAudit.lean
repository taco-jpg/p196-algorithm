import P5GrowingThreeRowChain
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization DecimalZeroGap
open P196.Direct196Nongrowth.P5GrowingThreeRowChain
set_option autoImplicit false
set_option Elab.async false

-- The full imported Q-target implication; all predicates are expanded.
example : ∀ (q : Nat → Nat) (N z : Nat),
    (carry q N=1 ∧ q 0=14 ∧ q 1=9 ∧ q 2=5 ∧
    carry q 0=0 ∧ carry q 1=1 ∧ carry q 2=1 ∧ carry q 3=0 ∧
    backCarry q N 0=1 ∧ backCarry q N 1=0 ∧ backCarry q N 2=0 ∧
    backCarry q N 5≤1 ∧
    ((z=13 ∧
        ((q 3=4 ∧ q 4=9 ∧ carry q 4=0 ∧ carry q 5=0 ∧
            backCarry q N 3=0 ∧ backCarry q N 4=0 ∧ backCarry q N 5=0) ∨
         (q 3=4 ∧ q 4=18 ∧ carry q 4=0 ∧ carry q 5=1 ∧
            backCarry q N 3=0 ∧ backCarry q N 4=1) ∨
         (q 3=13 ∧ q 4=18 ∧ carry q 4=1 ∧ carry q 5=1 ∧
            backCarry q N 3=1 ∧ backCarry q N 4=1))) ∨
     (z=14 ∧ q 3=4 ∧ q 4=9 ∧ carry q 4=0 ∧ carry q 5=0 ∧
        backCarry q N 3=0 ∧ backCarry q N 4=1 ∧ backCarry q N 5=1))) →
    (q 0=14 ∧ q 1=9 ∧ q 2=5 ∧
    ((q 3=4 ∧ (q 4=9 ∨ q 4=18)) ∨ (q 3=13 ∧ q 4=18))) :=
  @growing_profile_q_target

-- The full supplied three-row contract, including both expanded profiles.
example : ∀ (n t : Nat), 2≤t → ∀ (r q p : Nat → Nat) (M N L z : Nat),
    Canonical (orbit n (t-2)) r M →
    Canonical (orbit n (t-1)) q N →
    Canonical (orbit n t) p L →
    5≤L → (z=13 ∨ z=14) → carry (columnSum q N) N=1 →
    (columnSum p L 0=5 ∧ columnSum p L 1=4 ∧
      columnSum p L 2=15 ∧ columnSum p L 3=9 ∧ columnSum p L 4=z) →
    10≤L ∧ 9≤N ∧ M=N ∧ N+1=L ∧
    (z=14 → 12≤L ∧ 11≤N) ∧
    (columnSum q N 4=9 → 11≤L ∧ 10≤N) ∧
    nextWidth (columnSum q N) N=L ∧
    (∀ i, i<L → nextColumns (columnSum q N) N i=columnSum p L i) ∧
    (carry (columnSum q N) N=1 ∧ (columnSum q N) 0=14 ∧ (columnSum q N) 1=9 ∧ (columnSum q N) 2=5 ∧
    carry (columnSum q N) 0=0 ∧ carry (columnSum q N) 1=1 ∧ carry (columnSum q N) 2=1 ∧ carry (columnSum q N) 3=0 ∧
    backCarry (columnSum q N) N 0=1 ∧ backCarry (columnSum q N) N 1=0 ∧ backCarry (columnSum q N) N 2=0 ∧
    backCarry (columnSum q N) N 5≤1 ∧
    ((z=13 ∧
        (((columnSum q N) 3=4 ∧ (columnSum q N) 4=9 ∧ carry (columnSum q N) 4=0 ∧ carry (columnSum q N) 5=0 ∧
            backCarry (columnSum q N) N 3=0 ∧ backCarry (columnSum q N) N 4=0 ∧ backCarry (columnSum q N) N 5=0) ∨
         ((columnSum q N) 3=4 ∧ (columnSum q N) 4=18 ∧ carry (columnSum q N) 4=0 ∧ carry (columnSum q N) 5=1 ∧
            backCarry (columnSum q N) N 3=0 ∧ backCarry (columnSum q N) N 4=1) ∨
         ((columnSum q N) 3=13 ∧ (columnSum q N) 4=18 ∧ carry (columnSum q N) 4=1 ∧ carry (columnSum q N) 5=1 ∧
            backCarry (columnSum q N) N 3=1 ∧ backCarry (columnSum q N) N 4=1))) ∨
     (z=14 ∧ (columnSum q N) 3=4 ∧ (columnSum q N) 4=9 ∧ carry (columnSum q N) 4=0 ∧ carry (columnSum q N) 5=0 ∧
        backCarry (columnSum q N) N 3=0 ∧ backCarry (columnSum q N) N 4=1 ∧ backCarry (columnSum q N) N 5=1))) ∧
    ((columnSum q N) 0=14 ∧ (columnSum q N) 1=9 ∧ (columnSum q N) 2=5 ∧
    (((columnSum q N) 3=4 ∧ ((columnSum q N) 4=9 ∨ (columnSum q N) 4=18)) ∨ ((columnSum q N) 3=13 ∧ (columnSum q N) 4=18))) ∧
    nextWidth (columnSum r M) M=N ∧
    (∀ i, i<N → nextColumns (columnSum r M) M i=columnSum q N i) ∧
    (carry (columnSum r M) M=0 ∧ (columnSum r M) 0=7 ∧ (columnSum r M) 1=4 ∧ (columnSum r M) 2=12 ∧
    carry (columnSum r M) 1=0 ∧ carry (columnSum r M) 2=0 ∧ carry (columnSum r M) 3=1 ∧
    backCarry (columnSum r M) M 1=0 ∧ backCarry (columnSum r M) M 2=1 ∧ backCarry (columnSum r M) M 3=1 ∧
    (((columnSum q N) 3=4 ∧ (columnSum q N) 4=9 ∧ (columnSum r M) 3=11 ∧ (columnSum r M) 4=14 ∧
        carry (columnSum r M) 4=1 ∧ carry (columnSum r M) 5=1 ∧ backCarry (columnSum r M) M 4=1 ∧ backCarry (columnSum r M) M 5=0) ∨
     ((columnSum q N) 3=4 ∧ (columnSum q N) 4=18 ∧ (columnSum r M) 3=11 ∧ (columnSum r M) 4=18 ∧
        carry (columnSum r M) 4=1 ∧ carry (columnSum r M) 5=1 ∧ backCarry (columnSum r M) M 4=1 ∧ backCarry (columnSum r M) M 5=1) ∨
     ((columnSum q N) 3=13 ∧ (columnSum q N) 4=18 ∧ (columnSum r M) 3=16 ∧ (columnSum r M) 4=8 ∧
        carry (columnSum r M) 4=1 ∧ carry (columnSum r M) 5=0 ∧ backCarry (columnSum r M) M 4=0 ∧ backCarry (columnSum r M) M 5=1))) :=
  @canonical_growing_p_five_three_row_chain

#print axioms QTarget
#print axioms growing_profile_q_target
#print axioms canonical_growing_p_five_three_row_chain
