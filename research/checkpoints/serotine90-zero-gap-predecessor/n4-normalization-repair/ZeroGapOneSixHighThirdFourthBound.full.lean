import P196.Actual196NongrowthAdjacency.ZeroGapOneSixHighThirdFourthBound

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapOneSixHighThirdFourthBound
set_option autoImplicit false

example
    (v : Nat → Nat) (V : Nat)
    (hv : Admissible V v) (hV : 4 ≤ V)
    (h0 : nextColumns v V 0 = 1)
    (h1 : nextColumns v V 1 = 6)
    (h2 : nextColumns v V 2 = 13 ∨ nextColumns v V 2 = 14) :
    7 ≤ nextColumns v V 3 :=
  one_six_high_third_forces_fourth_at_least_seven v V hv hV h0 h1 h2

#print axioms P196.Actual196NongrowthAdjacency.ZeroGapOneSixHighThirdFourthBound.one_six_high_third_forces_fourth_at_least_seven
