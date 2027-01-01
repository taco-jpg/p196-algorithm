import P196.Actual196FifteenZeroSevenMixedSixthBounds

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FifteenZeroSevenMixedSixthBounds

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FifteenZeroSevenMixedSixthBounds.actual_fifteen_zero_seven_six_fifteen_sixth_bound
example
    (t L B : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[15,0,7,6,15,B]) : B≤9 := by
  exact @Actual196FifteenZeroSevenMixedSixthBounds.actual_fifteen_zero_seven_six_fifteen_sixth_bound t L B d hL hd hp
#print axioms Actual196FifteenZeroSevenMixedSixthBounds.actual_fifteen_zero_seven_six_fifteen_sixth_bound

#check @Actual196FifteenZeroSevenMixedSixthBounds.actual_fifteen_zero_seven_fifteen_six_sixth_bound
example
    (t L B : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[15,0,7,15,6,B]) : 9≤B := by
  exact @Actual196FifteenZeroSevenMixedSixthBounds.actual_fifteen_zero_seven_fifteen_six_sixth_bound t L B d hL hd hp
#print axioms Actual196FifteenZeroSevenMixedSixthBounds.actual_fifteen_zero_seven_fifteen_six_sixth_bound

#check @Actual196FifteenZeroSevenMixedSixthBounds.actual_fifteen_zero_seven_six_fifteen_sixth_bound
#check @Actual196FifteenZeroSevenMixedSixthBounds.actual_fifteen_zero_seven_fifteen_six_sixth_bound
