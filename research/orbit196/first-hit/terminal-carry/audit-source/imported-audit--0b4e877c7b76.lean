import P196.Actual196TwoTwoOneZeroTenIncomingHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196TwoTwoOneZeroTenIncomingHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196TwoTwoOneZeroTenIncomingHistory.actual_one_one_zero_ten_four_history
example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[1,1,0,10,4]) :
    OneOneZeroTenFourHistory t L d := by
  exact @Actual196TwoTwoOneZeroTenIncomingHistory.actual_one_one_zero_ten_four_history t L d hL hd hp
#print axioms Actual196TwoTwoOneZeroTenIncomingHistory.actual_one_one_zero_ten_four_history

#check @Actual196TwoTwoOneZeroTenIncomingHistory.actual_two_two_one_zero_ten_history
example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[2,2,1,0,10]) :
    TwoTwoOneZeroTenHistory t L d := by
  exact @Actual196TwoTwoOneZeroTenIncomingHistory.actual_two_two_one_zero_ten_history t L d hL hd hp
#print axioms Actual196TwoTwoOneZeroTenIncomingHistory.actual_two_two_one_zero_ten_history

#check @Actual196TwoTwoOneZeroTenIncomingHistory.actual_one_one_zero_ten_four_history
#check @Actual196TwoTwoOneZeroTenIncomingHistory.actual_two_two_one_zero_ten_history
