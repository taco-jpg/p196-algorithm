import P196.Actual196NongrowthAdjacency.OuterElevenTrace36

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.OuterElevenSupport

set_option autoImplicit false
set_option Elab.async false

example :
    ∀ (U : Nat → Nat) (L : Nat)
    (_hU : Admissible L U) (_hL : 4 ≤ L)
    (_hcU : carry U L = 0)
    (_hcT : carry (T U L) L = 0)
    (_hcR : carry (R U L) L = 0)
    (_hQ : Q U L 0 = 11)
    (_hUone : U 1 = 7) (_hUtwo : U 2 = 16)
    (_hTone : T U L 1 = 15) (_hTtwo : T U L 2 = 13)
    (_hUhigh : carry U (L - 3) = 1)
    (_hRhigh : carry (R U L) (L - 3) = 1)
    (_hsmall : U 3 ≤ 9), False :=
  P196.Actual196NongrowthAdjacency.OuterElevenSupport.trace36_fourth_contradiction

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenSupport.trace36_fourth_contradiction
