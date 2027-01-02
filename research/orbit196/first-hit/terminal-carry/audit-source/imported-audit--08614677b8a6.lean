import P196.Actual196HighFourthLowNineIncomingObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FifteenZeroSevenHighFourthUpperFifthAncestry
open Actual196OneEightFourteenFourteenFifthBound
open Actual196HighFourthUpperFifthTailRestriction
open Actual196HighFourthUpperFifthGrowingTail
open Actual196FiveFourteenGrowingFifthPorts
open Actual196HighFourthUpperFifthGrowingFifthPorts
open Actual196HighFourthSelectedGenuineFifth
open Actual196HighFourthThirteenSeventeenSharp
open Actual196HighFourthThirteenSeventeenHistory
open Actual196HighFourthEighteenSharp
open Actual196HighFourthEighteenNongrowingCut
open Actual196HighFourthLowerSixthNongrowingCut
open Actual196CommonLowNineAncestorObstruction
open Actual196HighFourthLowNineIncomingObstruction

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196HighFourthLowNineIncomingObstruction.refine_high_fourth_no_low_nine
example
    (t L b p : Nat) (d : Nat → Nat)
    (oldLower : HighFourthLowerSixthNongrowingCutHistory t L b p d)
    (oldEighteen : HighFourthEighteenNongrowingCutHistory t L b p d) :
    HighFourthNoLowNineHistory t L b p d := by
  exact @Actual196HighFourthLowNineIncomingObstruction.refine_high_fourth_no_low_nine
    t L b p d oldLower oldEighteen
#print axioms Actual196HighFourthLowNineIncomingObstruction.refine_high_fourth_no_low_nine

#check @Actual196HighFourthLowNineIncomingObstruction.actual_fifteen_zero_seven_high_fourth_no_low_nine
example
    (t L b p : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hb : b<2) (hpbit : p<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[15,0,7,15,14,7+b+9*p]) :
    HighFourthNoLowNineHistory t L b p d := by
  exact @Actual196HighFourthLowNineIncomingObstruction.actual_fifteen_zero_seven_high_fourth_no_low_nine
    t L b p d hL hb hpbit hd hp
#print axioms Actual196HighFourthLowNineIncomingObstruction.actual_fifteen_zero_seven_high_fourth_no_low_nine

#check @Actual196HighFourthLowNineIncomingObstruction.refine_high_fourth_no_low_nine
#check @Actual196HighFourthLowNineIncomingObstruction.actual_fifteen_zero_seven_high_fourth_no_low_nine
