import P196.Actual196ThreeLargeSecondObstruction

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection

#check @Actual196ThreeLargeSecondObstruction.actual_three_large_second_impossible

example
    (t L A : Nat) (d : Nat → Nat) (hL : 5≤L) (hA : 13≤A)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2=[3,A]) : False :=
  Actual196ThreeLargeSecondObstruction.actual_three_large_second_impossible
    t L A d hL hA hd hp

#print axioms Actual196ThreeLargeSecondObstruction.actual_three_large_second_impossible

#check @Actual196ThreeLargeSecondObstruction.actual_three_large_second_impossible
