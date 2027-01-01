import P196.Actual196FifteenZeroSevenFifteenFifteenPositiveObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FifteenZeroSevenFifteenFifteenPositiveObstruction

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FifteenZeroSevenFifteenFifteenPositiveObstruction.actual_fifteen_zero_seven_fifteen_fifteen_positive_impossible
example
    (t L B : Nat) (d : Nat → Nat) (hL : 7≤L) (hB : 1≤B)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[15,0,7,15,15,B]) : False := by
  exact @Actual196FifteenZeroSevenFifteenFifteenPositiveObstruction.actual_fifteen_zero_seven_fifteen_fifteen_positive_impossible
    t L B d hL hB hd hp
#print axioms Actual196FifteenZeroSevenFifteenFifteenPositiveObstruction.actual_fifteen_zero_seven_fifteen_fifteen_positive_impossible

#check @Actual196FifteenZeroSevenFifteenFifteenPositiveObstruction.actual_fifteen_zero_seven_fifteen_fifteen_positive_impossible
