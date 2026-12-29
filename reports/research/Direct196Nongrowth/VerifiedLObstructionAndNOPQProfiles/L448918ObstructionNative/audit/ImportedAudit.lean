import P196.Direct196Nongrowth.LFourFourEightNineEighteenObstruction
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
open P196.Direct196Nongrowth.LFourFourEightNineEighteenObstruction

example
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (hN : 5 ≤ N)
    (hWord : nextColumns q N 0 = 4 ∧ nextColumns q N 1 = 4 ∧
      nextColumns q N 2 = 8 ∧ nextColumns q N 3 = 9 ∧
      nextColumns q N 4 = 18) : False :=
  no_l_448918 q N hq hN hWord

example
    (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t)
    (m l : Nat → Nat) (M L : Nat)
    (hm : Canonical (orbit n (t - 1)) m M)
    (hl : Canonical (orbit n t) l L) (hL : 5 ≤ L)
    (hWord : columnSum l L 0 = 4 ∧ columnSum l L 1 = 4 ∧
      columnSum l L 2 = 8 ∧ columnSum l L 3 = 9 ∧ columnSum l L 4 = 18) :
    False :=
  numeric_no_l_448918 n t hn ht m l M L hm hl hL hWord

#print axioms no_l_448918
#print axioms numeric_no_l_448918
