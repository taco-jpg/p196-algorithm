import P196.Direct196Nongrowth.LFourFourEightNineFourteenParents
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.LFourFourEightNineFourteenParents
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (hN : 5 ≤ N) (hZero : carry q N = 0)
    (hWord : nextColumns q N 0 = 4 ∧ nextColumns q N 1 = 4 ∧ nextColumns q N 2 = 8 ∧
      ((nextColumns q N 3 = 9 ∧
          (nextColumns q N 4 = 15 ∨ nextColumns q N 4 = 17 ∨ nextColumns q N 4 = 16 ∨ nextColumns q N 4 = 18)) ∨
       (nextColumns q N 3 = 14 ∧
          (nextColumns q N 4 = 14 ∨ nextColumns q N 4 = 17 ∨ nextColumns q N 4 = 16 ∨ nextColumns q N 4 = 18)))) :
    q 0 = 2 ∧ q 1 = 2 ∧ q 2 = 4 ∧
      carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q 3 = 0 ∧
      backCarry q N 1 = 0 ∧ backCarry q N 2 = 0 ∧ backCarry q N 3 = 0 ∧
      ((nextColumns q N 3 = 9 ∧ q 3 = 4 ∧ carry q 4 = 0 ∧ backCarry q N 4 = 1 ∧
          ((nextColumns q N 4 = 15 ∧ q 4 = 17 ∧ carry q 5 = 1 ∧ backCarry q N 5 = 1) ∨
           (nextColumns q N 4 = 17 ∧ q 4 = 18 ∧ carry q 5 = 1 ∧ backCarry q N 5 = 1) ∨
           (nextColumns q N 4 = 16 ∧ q 4 = 18 ∧ carry q 5 = 1 ∧ backCarry q N 5 = 0))) ∨
       (nextColumns q N 3 = 14 ∧ q 3 = 7 ∧ carry q 4 = 0 ∧ backCarry q N 4 = 0 ∧
          ((nextColumns q N 4 = 14 ∧ q 4 = 7 ∧ carry q 5 = 0 ∧ backCarry q N 5 = 0) ∨
           (nextColumns q N 4 = 17 ∧ q 4 = 8 ∧ carry q 5 = 0 ∧ backCarry q N 5 = 1) ∨
           (nextColumns q N 4 = 16 ∧ q 4 = 8 ∧ carry q 5 = 0 ∧ backCarry q N 5 = 0) ∨
           (nextColumns q N 4 = 18 ∧ q 4 = 9 ∧ carry q 5 = 0 ∧ backCarry q N 5 = 0)))) :=
  nongrowing_l_nine_fourteen_profile q N hq hN hZero hWord

example
    (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t)
    (m l : Nat → Nat) (M L : Nat)
    (hm : Canonical (orbit n (t - 1)) m M)
    (hl : Canonical (orbit n t) l L) (hL : 5 ≤ L)
    (hWord : columnSum l L 0 = 4 ∧ columnSum l L 1 = 4 ∧ columnSum l L 2 = 8 ∧
      ((columnSum l L 3 = 9 ∧
          (columnSum l L 4 = 15 ∨ columnSum l L 4 = 17 ∨ columnSum l L 4 = 16 ∨ columnSum l L 4 = 18)) ∨
       (columnSum l L 3 = 14 ∧
          (columnSum l L 4 = 14 ∨ columnSum l L 4 = 17 ∨ columnSum l L 4 = 16 ∨ columnSum l L 4 = 18)))) :
    nextWidth (columnSum m M) M = L ∧
      (∀ i, i < L → nextColumns (columnSum m M) M i = columnSum l L i) ∧
      ((carry (columnSum m M) M = 0 ∧ M = L ∧
        columnSum m M 0 = 2 ∧ columnSum m M 1 = 2 ∧ columnSum m M 2 = 4 ∧
      carry (columnSum m M) 1 = 0 ∧ carry (columnSum m M) 2 = 0 ∧ carry (columnSum m M) 3 = 0 ∧
      backCarry (columnSum m M) M 1 = 0 ∧ backCarry (columnSum m M) M 2 = 0 ∧ backCarry (columnSum m M) M 3 = 0 ∧
      ((columnSum l L 3 = 9 ∧ columnSum m M 3 = 4 ∧ carry (columnSum m M) 4 = 0 ∧ backCarry (columnSum m M) M 4 = 1 ∧
          ((columnSum l L 4 = 15 ∧ columnSum m M 4 = 17 ∧ carry (columnSum m M) 5 = 1 ∧ backCarry (columnSum m M) M 5 = 1) ∨
           (columnSum l L 4 = 17 ∧ columnSum m M 4 = 18 ∧ carry (columnSum m M) 5 = 1 ∧ backCarry (columnSum m M) M 5 = 1) ∨
           (columnSum l L 4 = 16 ∧ columnSum m M 4 = 18 ∧ carry (columnSum m M) 5 = 1 ∧ backCarry (columnSum m M) M 5 = 0))) ∨
       (columnSum l L 3 = 14 ∧ columnSum m M 3 = 7 ∧ carry (columnSum m M) 4 = 0 ∧ backCarry (columnSum m M) M 4 = 0 ∧
          ((columnSum l L 4 = 14 ∧ columnSum m M 4 = 7 ∧ carry (columnSum m M) 5 = 0 ∧ backCarry (columnSum m M) M 5 = 0) ∨
           (columnSum l L 4 = 17 ∧ columnSum m M 4 = 8 ∧ carry (columnSum m M) 5 = 0 ∧ backCarry (columnSum m M) M 5 = 1) ∨
           (columnSum l L 4 = 16 ∧ columnSum m M 4 = 8 ∧ carry (columnSum m M) 5 = 0 ∧ backCarry (columnSum m M) M 5 = 0) ∨
           (columnSum l L 4 = 18 ∧ columnSum m M 4 = 9 ∧ carry (columnSum m M) 5 = 0 ∧ backCarry (columnSum m M) M 5 = 0))))) ∨
       (carry (columnSum m M) M = 1 ∧ L = M + 1)) :=
  l_four_four_eight_nine_fourteen_parents n t hn ht m l M L hm hl hL hWord

#print axioms nongrowing_l_nine_fourteen_profile
#print axioms l_four_four_eight_nine_fourteen_parents
