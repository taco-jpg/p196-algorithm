import P196.Actual196OneFourThreeLargeFourthObstruction

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn

example
    (t L F : Nat) (d : Nat → Nat)
    (hL : 5≤L) (hF : 11≤F)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[1,4,3,F]) : False :=
  Actual196OneFourThreeLargeFourthObstruction.actual_one_four_three_large_fourth_impossible t L F d hL hF hd hp

#check @Actual196OneFourThreeLargeFourthObstruction.actual_one_four_three_large_fourth_impossible
#print axioms Actual196OneFourThreeLargeFourthObstruction.actual_one_four_three_large_fourth_impossible

#check @Actual196OneFourThreeLargeFourthObstruction.actual_one_four_three_large_fourth_impossible
