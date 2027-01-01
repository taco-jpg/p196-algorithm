import P196.Actual196FifteenZeroTwelveFivePositiveObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FifteenZeroTwelveFivePositiveObstruction

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FifteenZeroTwelveFivePositiveObstruction.actual_fifteen_zero_twelve_five_positive_impossible
example
    (t L B : Nat) (d : Nat → Nat) (hL : 6≤L) (hB : 1≤B)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[15,0,12,5,B]) : False := by
  exact @Actual196FifteenZeroTwelveFivePositiveObstruction.actual_fifteen_zero_twelve_five_positive_impossible
    t L B d hL hB hd hp
#print axioms Actual196FifteenZeroTwelveFivePositiveObstruction.actual_fifteen_zero_twelve_five_positive_impossible

#check @Actual196FifteenZeroTwelveFivePositiveObstruction.actual_fifteen_zero_twelve_five_positive_impossible
