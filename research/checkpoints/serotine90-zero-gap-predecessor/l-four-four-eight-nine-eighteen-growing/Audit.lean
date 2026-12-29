import P196.Direct196Nongrowth.LFourFourEightNineEighteenGrowing
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.LFourFourEightNineEighteenGrowing
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (hN : 5 ≤ N) (hZero : carry q N = 0)
    (h0 : nextColumns q N 0 = 4) (h1 : nextColumns q N 1 = 4)
    (h2 : nextColumns q N 2 = 8) (h3 : nextColumns q N 3 = 9)
    (h4 : nextColumns q N 4 = 18) : False :=
  no_nongrowing_l_448918 q N hq hN hZero h0 h1 h2 h3 h4

example
    (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t)
    (m l : Nat → Nat) (M L : Nat)
    (hm : Canonical (orbit n (t - 1)) m M)
    (hl : Canonical (orbit n t) l L) (hL : 5 ≤ L)
    (hWord : columnSum l L 0 = 4 ∧ columnSum l L 1 = 4 ∧
      columnSum l L 2 = 8 ∧ columnSum l L 3 = 9 ∧ columnSum l L 4 = 18) :
    9 ≤ L ∧ 8 ≤ M ∧ carry (columnSum m M) M = 1 ∧ L = M + 1 ∧
      nextWidth (columnSum m M) M = L ∧
      (∀ i, i < L → nextColumns (columnSum m M) M i = columnSum l L i) ∧
      columnSum m M 0 = 13 ∧ carry (columnSum m M) 1 = 1 ∧
      backCarry (columnSum m M) M 1 ≤ 1 :=
  l_448918_forces_growing_predecessor n t hn ht m l M L hm hl hL hWord

#print axioms no_nongrowing_l_448918
#print axioms l_448918_forces_growing_predecessor
