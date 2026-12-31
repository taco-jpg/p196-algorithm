import P196.Actual196FirstGrowingSixteenFourteenIncoming

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge SevenColumnProjection

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L : Nat) (i : Nat → Nat) (hL : 8≤L)
    (hi : Canonical (orbit 196 t) i L)
    (hp : wordPrefix (columnSum i L) 6=[1,3,6,8,13,17])
    (h6 : columnSum i L 6=16) (h7 : columnSum i L 7=14) :
    5≤columnSum i L 8 := by
  exact Actual196FirstGrowingSixteenFourteenIncoming.actual_sixteen_fourteen_eighth_at_least_five t L i hL hi hp h6 h7

#check @Actual196FirstGrowingSixteenFourteenIncoming.actual_sixteen_fourteen_eighth_at_least_five
#print axioms Actual196FirstGrowingSixteenFourteenIncoming.actual_sixteen_fourteen_eighth_at_least_five


#check @Actual196FirstGrowingSixteenFourteenIncoming.actual_sixteen_fourteen_eighth_at_least_five
