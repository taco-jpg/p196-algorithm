import P196.Actual196SixteenTwelveZeroTwelveZeroObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196SixteenTwelveZeroTwelveZeroObstruction

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196SixteenTwelveZeroTwelveZeroObstruction.actual_sixteen_twelve_zero_twelve_zero_impossible
example
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[16,12,0,12,0]) : False := by
  exact @Actual196SixteenTwelveZeroTwelveZeroObstruction.actual_sixteen_twelve_zero_twelve_zero_impossible t L d hL hd hp
#print axioms Actual196SixteenTwelveZeroTwelveZeroObstruction.actual_sixteen_twelve_zero_twelve_zero_impossible

#check @Actual196SixteenTwelveZeroTwelveZeroObstruction.actual_sixteen_twelve_zero_twelve_zero_impossible
