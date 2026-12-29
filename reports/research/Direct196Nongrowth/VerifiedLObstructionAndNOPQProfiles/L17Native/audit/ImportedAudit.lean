import P196.Direct196Nongrowth.LFourFourEightSeventeenSmallParents
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.LFourFourEightSeventeenSmallParents
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (hN : 5 ≤ N) (hGrow : carry q N = 1)
    (h0 : nextColumns q N 0 = 4) (h1 : nextColumns q N 1 = 4)
    (h2 : nextColumns q N 2 = 8) (h3 : nextColumns q N 3 = 17)
    (h4 : nextColumns q N 4 = 2 ∨ nextColumns q N 4 = 3) : False :=
  no_growing_l_44817_two_three q N hq hN hGrow h0 h1 h2 h3 h4

example
    (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t)
    (m l : Nat → Nat) (M L : Nat)
    (hm : Canonical (orbit n (t - 1)) m M)
    (hl : Canonical (orbit n t) l L) (hL : 5 ≤ L)
    (hWord : columnSum l L 0 = 4 ∧ columnSum l L 1 = 4 ∧
      columnSum l L 2 = 8 ∧ columnSum l L 3 = 17 ∧
      (columnSum l L 4 = 2 ∨ columnSum l L 4 = 3)) :
    9 ≤ L ∧ 9 ≤ M ∧ carry (columnSum m M) M = 0 ∧ M = L ∧
      nextWidth (columnSum m M) M = L ∧
      (∀ i, i < L → nextColumns (columnSum m M) M i = columnSum l L i) ∧
      columnSum m M 0 = 2 ∧ columnSum m M 1 = 2 ∧
      columnSum m M 2 = 4 ∧ columnSum m M 3 = 8 ∧ columnSum m M 4 = 11 ∧
      carry (columnSum m M) 1 = 0 ∧ carry (columnSum m M) 2 = 0 ∧
      carry (columnSum m M) 3 = 0 ∧ carry (columnSum m M) 4 = 0 ∧
      carry (columnSum m M) 5 = 1 ∧
      backCarry (columnSum m M) M 1 = 0 ∧ backCarry (columnSum m M) M 2 = 0 ∧
      backCarry (columnSum m M) M 3 = 0 ∧ backCarry (columnSum m M) M 4 = 1 ∧
      ((columnSum l L 4 = 2 ∧ backCarry (columnSum m M) M 5 = 0) ∨
       (columnSum l L 4 = 3 ∧ backCarry (columnSum m M) M 5 = 1)) :=
  l_44817_two_three_same_m n t hn ht m l M L hm hl hL hWord

#print axioms no_growing_l_44817_two_three
#print axioms l_44817_two_three_same_m
