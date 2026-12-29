import P196.Direct196Nongrowth.Earlier000OneSixFourFourth

open Lychrel196 DecimalDigits FoldedDecimal
open P196.Direct196Nongrowth.Earlier000OneSixFourFourth

set_option autoImplicit false

example (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 3 ≤ L)
    (h0 : nextColumns q L 0 = 1)
    (h1 : nextColumns q L 1 = 6)
    (h2 : nextColumns q L 2 = 4) :
    4 ≤ L ∧ 5 ≤ nextWidth q L ∧ 9 ≤ nextColumns q L 3 :=
  one_six_four_fourth_lower_bound q L ha hL h0 h1 h2

example (t L : Nat) (p : Nat → Nat) (ht : 2 ≤ t)
    (hp : Canonical (orbit 196 t) p L) (hL : 3 ≤ L)
    (h0 : columnSum p L 0 = 1)
    (h1 : columnSum p L 1 = 6)
    (h2 : columnSum p L 2 = 4) :
    5 ≤ L ∧ 9 ≤ columnSum p L 3 :=
  actual196_one_six_four_fourth_lower_bound t L p ht hp hL h0 h1 h2

#print axioms one_six_four_fourth_lower_bound
#print axioms actual196_one_six_four_fourth_lower_bound
