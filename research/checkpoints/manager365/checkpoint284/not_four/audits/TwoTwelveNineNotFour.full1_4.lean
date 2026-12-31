import P196.Direct196Nongrowth.KFourTwoTwelveNineNotFour

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourTwoTwelveNineIncomingCore
open Direct196Nongrowth.KFourOneSixFourIncomingCore
open Direct196Nongrowth.KFourTenFourteenNineIncomingCore
open Direct196Nongrowth.KFourFiveSevenFourIncomingCore
open Direct196Nongrowth.KFourTwoTwelveNineModeSplit
open Direct196Nongrowth.KFourTwoTwelveNineFourthRefinement
open Direct196Nongrowth.KFourFourteenTwoElevenIncomingCore
open Direct196Nongrowth.KFourTwoTwelveNineJointFourth
open Direct196Nongrowth.KFourSevenFiveFifteenEighteenIncomingCore
open Direct196Nongrowth.KFourTwoTwelveNineEighteenIncoming
open Direct196Nongrowth.KFourSevenFiveFifteenIndexFourCore
open Direct196Nongrowth.KFourTwoTwelveNineIndexFour
open Direct196Nongrowth.KFourTwoTwelveNineNotFourCore

set_option autoImplicit false
set_option Elab.async false

/- Full 4-input proposition: Direct196Nongrowth.KFourTwoTwelveNineNotFour.supplied_two_twelve_nine_not_four. -/
example
    (k H : Nat) (a : Nat → Nat)
    (hOld : GenuineTwoTwelveNineIndexFour k H a) :
    GenuineTwoTwelveNineIndexFour k H a ∧ columnSum a H 3 ≠ 4 := by
  exact Direct196Nongrowth.KFourTwoTwelveNineNotFour.supplied_two_twelve_nine_not_four k H a hOld

#print axioms Direct196Nongrowth.KFourTwoTwelveNineNotFour.supplied_two_twelve_nine_not_four
