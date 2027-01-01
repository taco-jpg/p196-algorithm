import P196.Actual196SixteenTwelveZeroThreeObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196SixteenTwelveZeroThreeObstruction

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196SixteenTwelveZeroThreeObstruction.actual_four_three_zero_zero_impossible
example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[4,3,0,0]) : False := by
  exact @Actual196SixteenTwelveZeroThreeObstruction.actual_four_three_zero_zero_impossible t L d hL hd hp
#print axioms Actual196SixteenTwelveZeroThreeObstruction.actual_four_three_zero_zero_impossible

#check @Actual196SixteenTwelveZeroThreeObstruction.actual_eight_six_zero_one_impossible
example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[8,6,0,1]) : False := by
  exact @Actual196SixteenTwelveZeroThreeObstruction.actual_eight_six_zero_one_impossible t L d hL hd hp
#print axioms Actual196SixteenTwelveZeroThreeObstruction.actual_eight_six_zero_one_impossible

#check @Actual196SixteenTwelveZeroThreeObstruction.actual_sixteen_twelve_zero_three_impossible
example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[16,12,0,3]) : False := by
  exact @Actual196SixteenTwelveZeroThreeObstruction.actual_sixteen_twelve_zero_three_impossible t L d hL hd hp
#print axioms Actual196SixteenTwelveZeroThreeObstruction.actual_sixteen_twelve_zero_three_impossible

#check @Actual196SixteenTwelveZeroThreeObstruction.actual_four_three_zero_zero_impossible
#check @Actual196SixteenTwelveZeroThreeObstruction.actual_eight_six_zero_one_impossible
#check @Actual196SixteenTwelveZeroThreeObstruction.actual_sixteen_twelve_zero_three_impossible
