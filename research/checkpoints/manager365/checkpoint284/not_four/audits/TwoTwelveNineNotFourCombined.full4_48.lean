import P196.Direct196Nongrowth.KFourTwoTwelveNineNotFourCore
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

/- Full 8-input definition-body equivalence: Direct196Nongrowth.KFourTwoTwelveNineNotFourCore.GrowingElevenLowCases. -/
example
    (p3 p4 w4 cp4 cp5 bp3 bp4 bp5 : Nat)  :
    Direct196Nongrowth.KFourTwoTwelveNineNotFourCore.GrowingElevenLowCases p3 p4 w4 cp4 cp5 bp3 bp4 bp5 ↔
      ((p3 = 9 ∧ p4 = 0 ∧ w4 = 9 ∧ cp4 = 0 ∧ cp5 = 0 ∧
    bp3 = 0 ∧ bp4 = 0) ∨
  (p3 = 18 ∧ p4 = 0 ∧ w4 = 9 ∧ cp4 = 1 ∧ cp5 = 0 ∧
    bp3 = 1 ∧ bp4 = 0) ∨
  (p3 = 18 ∧ p4 = 9 ∧ w4 = 8 ∧ cp4 = 1 ∧ cp5 = 1 ∧
    bp3 = 1 ∧ bp4 = 0 ∧ bp5 = 0) ∨
  (p3 = 18 ∧ p4 = 9 ∧ w4 = 9 ∧ cp4 = 1 ∧ cp5 = 1 ∧
    bp3 = 1 ∧ bp4 = 1 ∧ bp5 = 1)) := Iff.rfl

/- Full 17-input proposition: Direct196Nongrowth.KFourTwoTwelveNineNotFourCore.growing_eleven_reflected_zero_cases. -/
example
    (p3 p4 w4 cp4 cp5 bp3 bp4 bp5 bw5 : Nat)
    (hP4 : p4 ≤ 18) (hBP5 : bp5 ≤ 1) (hBW5 : bw5 ≤ 1)
    (hPorts :
      (p3 = 9 ∧ cp4 = 0 ∧ bp3 = 0 ∧ bp4 = 0) ∨
      (p3 = 18 ∧ cp4 = 1 ∧ bp3 = 1))
    (hCarry : cp5 = (p4 + cp4) / 10)
    (hBackP : bp4 = (p4 + bp5) / 10)
    (hBackW : (w4 + bw5) / 10 = 0)
    (hMap : w4 + 10 * (cp5 + bp3) = p4 + p3 + cp4 + bp4) :
    GrowingElevenLowCases p3 p4 w4 cp4 cp5 bp3 bp4 bp5 ∧
      (w4 = 8 ∨ w4 = 9) ∧ (w4 = 9 → bw5 = 0) := by
  exact Direct196Nongrowth.KFourTwoTwelveNineNotFourCore.growing_eleven_reflected_zero_cases p3 p4 w4 cp4 cp5 bp3 bp4 bp5 bw5 hP4 hBP5 hBW5 hPorts hCarry hBackP hBackW hMap

/- Full 19-input proposition: Direct196Nongrowth.KFourTwoTwelveNineNotFourCore.low_two_return_impossible. -/
example
    (w4 v4 c4 cw5 cv5 bw5 bv4 bv5 bc5 : Nat)
    (hW : w4 = 8 ∨ w4 = 9)
    (hBW5 : bw5 ≤ 1) (hBV5 : bv5 ≤ 1)
    (hBackW : (w4 + bw5) / 10 = 0)
    (hCarryW : cw5 = (w4 + 1) / 10)
    (hWV : v4 + 10 * cw5 = 2 * w4 + 1 + bw5)
    (hCarryV : cv5 = v4 / 10)
    (hBackV : bv4 = (v4 + bv5) / 10)
    (hVC : c4 + 10 * cv5 = v4 + 2 + bv4)
    (hBackC : (c4 + bc5) / 10 = 0) : False := by
  exact Direct196Nongrowth.KFourTwoTwelveNineNotFourCore.low_two_return_impossible w4 v4 c4 cw5 cv5 bw5 bv4 bv5 bc5 hW hBW5 hBV5 hBackW hCarryW hWV hCarryV hBackV hVC hBackC

/- Full 4-input proposition: Direct196Nongrowth.KFourTwoTwelveNineNotFour.supplied_two_twelve_nine_not_four. -/
example
    (k H : Nat) (a : Nat → Nat)
    (hOld : GenuineTwoTwelveNineIndexFour k H a) :
    GenuineTwoTwelveNineIndexFour k H a ∧ columnSum a H 3 ≠ 4 := by
  exact Direct196Nongrowth.KFourTwoTwelveNineNotFour.supplied_two_twelve_nine_not_four k H a hOld

#print axioms Direct196Nongrowth.KFourTwoTwelveNineNotFourCore.GrowingElevenLowCases
#print axioms Direct196Nongrowth.KFourTwoTwelveNineNotFourCore.growing_eleven_reflected_zero_cases
#print axioms Direct196Nongrowth.KFourTwoTwelveNineNotFourCore.low_two_return_impossible
#print axioms Direct196Nongrowth.KFourTwoTwelveNineNotFour.supplied_two_twelve_nine_not_four
