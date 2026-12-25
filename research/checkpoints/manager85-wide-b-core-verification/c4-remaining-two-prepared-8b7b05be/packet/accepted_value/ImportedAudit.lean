import P196Research70.BWideCFourResidue

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Overflow

set_option autoImplicit false
set_option Elab.async false

example
    (t L m : Nat) (e : Nat → Nat) (a b : Nat) (ht : 0 < t)
    (hL : L = 2 * (m + 4) + 4)
    (hcan : Canonical (orbit 196 (t - 1)) e L)
    (hp : wordPrefix (columnSum e L) (m + 4) = ZeroGapB.source m)
    (h0 : columnSum e L (m + 4) = a)
    (h1 : columnSum e L (m + 4 + 1) = b) :
    orbit 196 t % 9 = (8 + 2 * (a + b)) % 9 :=
  P196Research70.BWideCFourResidue.actual196_cfour_middle_mod_nine
    t L m e a b ht hL hcan hp h0 h1

example
    (t L m : Nat) (e : Nat → Nat) (ht : 0 < t)
    (hL : L = 2 * (m + 4) + 4)
    (hcan : Canonical (orbit 196 (t - 1)) e L)
    (hp : wordPrefix (columnSum e L) (m + 4) = ZeroGapB.source m)
    (h0 : columnSum e L (m + 4) = 5)
    (h1 : columnSum e L (m + 4 + 1) = 15) :
    orbit 196 t % 9 = 3 :=
  P196Research70.BWideCFourResidue.actual196_cfour_nonzero_middle_mod_nine
    t L m e ht hL hcan hp h0 h1

example
    (t L m : Nat) (e : Nat → Nat) (ht : 0 < t)
    (hL : L = 2 * (m + 4) + 4)
    (hcan : Canonical (orbit 196 (t - 1)) e L)
    (hp : wordPrefix (columnSum e L) (m + 4) = ZeroGapB.source m)
    (h0 : columnSum e L (m + 4) = 0)
    (h1 : columnSum e L (m + 4 + 1) = 0) :
    orbit 196 t % 9 = 8 :=
  P196Research70.BWideCFourResidue.actual196_cfour_zero_middle_mod_nine
    t L m e ht hL hcan hp h0 h1

#print axioms P196Research70.BWideCFourResidue.actual196_cfour_middle_mod_nine
#print axioms P196Research70.BWideCFourResidue.actual196_cfour_nonzero_middle_mod_nine
#print axioms P196Research70.BWideCFourResidue.actual196_cfour_zero_middle_mod_nine
