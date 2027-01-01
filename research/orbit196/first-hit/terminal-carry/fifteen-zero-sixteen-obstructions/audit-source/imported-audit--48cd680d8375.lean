import P196.Actual196FifteenZeroSixteenSixLowFifthObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FifteenZeroSixteenSixLowFifthObstruction

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FifteenZeroSixteenSixLowFifthObstruction.actual_fifteen_zero_sixteen_six_low_fifth_impossible
example
    (t L B : Nat) (d : Nat → Nat) (hL : 6≤L) (hB : B≤16)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[15,0,16,6,B]) : False := by
  exact @Actual196FifteenZeroSixteenSixLowFifthObstruction.actual_fifteen_zero_sixteen_six_low_fifth_impossible
    t L B d hL hB hd hp
#print axioms Actual196FifteenZeroSixteenSixLowFifthObstruction.actual_fifteen_zero_sixteen_six_low_fifth_impossible

#check @Actual196FifteenZeroSixteenSixLowFifthObstruction.actual_fifteen_zero_sixteen_six_low_fifth_impossible
