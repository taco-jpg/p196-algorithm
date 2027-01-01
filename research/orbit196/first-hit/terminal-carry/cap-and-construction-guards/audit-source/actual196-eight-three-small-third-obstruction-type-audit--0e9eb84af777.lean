import P196.Actual196EightThreeSmallThirdObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge SevenColumnProjection

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L v w : Nat) (d : Nat → Nat) (hL : 5≤L) (hv : v≤8)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[8,3,v,w]) : False := by
  exact Actual196EightThreeSmallThirdObstruction.actual_eight_three_small_third_impossible t L v w d hL hv hd hp

#check @Actual196EightThreeSmallThirdObstruction.actual_eight_three_small_third_impossible
#print axioms Actual196EightThreeSmallThirdObstruction.actual_eight_three_small_third_impossible

#check @Actual196EightThreeSmallThirdObstruction.actual_eight_three_small_third_impossible
