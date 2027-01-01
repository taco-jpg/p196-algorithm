import P196.Actual196SixteenSixteenEightFourZeroThreeFlatHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196SixteenSixteenEightFourZeroThreeFlatHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196SixteenSixteenEightFourZeroThreeFlatHistory.actual_four_four_two_one_zero_history
example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[4,4,2,1,0]) :
    FourFourTwoOneZeroHistory t L d := by
  exact @Actual196SixteenSixteenEightFourZeroThreeFlatHistory.actual_four_four_two_one_zero_history t L d hL hd hp
#print axioms Actual196SixteenSixteenEightFourZeroThreeFlatHistory.actual_four_four_two_one_zero_history

#check @Actual196SixteenSixteenEightFourZeroThreeFlatHistory.actual_eight_eight_four_two_zero_history
example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[8,8,4,2,0]) :
    EightEightFourTwoZeroHistory t L d := by
  exact @Actual196SixteenSixteenEightFourZeroThreeFlatHistory.actual_eight_eight_four_two_zero_history t L d hL hd hp
#print axioms Actual196SixteenSixteenEightFourZeroThreeFlatHistory.actual_eight_eight_four_two_zero_history

#check @Actual196SixteenSixteenEightFourZeroThreeFlatHistory.actual_sixteen_sixteen_eight_four_zero_history
example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[16,16,8,4,0]) :
    SixteenSixteenEightFourZeroHistory t L d := by
  exact @Actual196SixteenSixteenEightFourZeroThreeFlatHistory.actual_sixteen_sixteen_eight_four_zero_history t L d hL hd hp
#print axioms Actual196SixteenSixteenEightFourZeroThreeFlatHistory.actual_sixteen_sixteen_eight_four_zero_history


#check @Actual196SixteenSixteenEightFourZeroThreeFlatHistory.actual_four_four_two_one_zero_history
#check @Actual196SixteenSixteenEightFourZeroThreeFlatHistory.actual_eight_eight_four_two_zero_history
#check @Actual196SixteenSixteenEightFourZeroThreeFlatHistory.actual_sixteen_sixteen_eight_four_zero_history
