import P196.CapActualTwoFiveEightLowFourthObstruction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open CapActualTwoFiveEightLowFourthObstruction

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @CapActualTwoFiveEightLowFourthObstruction.actual_two_five_eight_low_fourth_impossible
example
    (t L v : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hv : v≤3)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,5,8,v]) : False :=
  CapActualTwoFiveEightLowFourthObstruction.actual_two_five_eight_low_fourth_impossible t L v d hL hv hd hp
#print axioms CapActualTwoFiveEightLowFourthObstruction.actual_two_five_eight_low_fourth_impossible

#check @CapActualTwoFiveEightLowFourthObstruction.actual_two_five_eight_low_fourth_impossible
