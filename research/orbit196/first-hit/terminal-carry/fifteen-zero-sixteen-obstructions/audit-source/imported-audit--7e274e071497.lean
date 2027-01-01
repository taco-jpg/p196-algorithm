import P196.Actual196FifteenZeroSixteenFifteenObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FifteenZeroSixteenFifteenObstruction

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FifteenZeroSixteenFifteenObstruction.actual_fifteen_zero_sixteen_fifteen_impossible
example
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[15,0,16,15]) : False := by
  exact @Actual196FifteenZeroSixteenFifteenObstruction.actual_fifteen_zero_sixteen_fifteen_impossible t L d hL hd hp
#print axioms Actual196FifteenZeroSixteenFifteenObstruction.actual_fifteen_zero_sixteen_fifteen_impossible

#check @Actual196FifteenZeroSixteenFifteenObstruction.actual_fifteen_zero_sixteen_fifteen_impossible
