import P196.Actual196FourZeroEightOneSixteenThreeObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open Actual196FourZeroEightOneSixteenThreeObstruction
set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FourZeroEightOneSixteenThreeObstruction.actual_four_zero_width_five_impossible
example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2=[4,0]) : False := by
  exact @Actual196FourZeroEightOneSixteenThreeObstruction.actual_four_zero_width_five_impossible t L d hL hd hp
#print axioms Actual196FourZeroEightOneSixteenThreeObstruction.actual_four_zero_width_five_impossible

#check @Actual196FourZeroEightOneSixteenThreeObstruction.actual_eight_one_width_five_impossible
example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2=[8,1]) : False := by
  exact @Actual196FourZeroEightOneSixteenThreeObstruction.actual_eight_one_width_five_impossible t L d hL hd hp
#print axioms Actual196FourZeroEightOneSixteenThreeObstruction.actual_eight_one_width_five_impossible

#check @Actual196FourZeroEightOneSixteenThreeObstruction.actual_sixteen_three_width_five_impossible
example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2=[16,3]) : False := by
  exact @Actual196FourZeroEightOneSixteenThreeObstruction.actual_sixteen_three_width_five_impossible t L d hL hd hp
#print axioms Actual196FourZeroEightOneSixteenThreeObstruction.actual_sixteen_three_width_five_impossible

#check @Actual196FourZeroEightOneSixteenThreeObstruction.actual_four_zero_width_five_impossible
#check @Actual196FourZeroEightOneSixteenThreeObstruction.actual_eight_one_width_five_impossible
#check @Actual196FourZeroEightOneSixteenThreeObstruction.actual_sixteen_three_width_five_impossible
