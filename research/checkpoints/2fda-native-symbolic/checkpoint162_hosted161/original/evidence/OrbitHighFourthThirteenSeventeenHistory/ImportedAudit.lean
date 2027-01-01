import P196.Actual196HighFourthThirteenSeventeenHistory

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

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196HighFourthThirteenSeventeenHistory.refine_sixteen_twelve_lower_sixth
example
    (t L H : Nat) (d : Nat → Nat)
    (old : SixteenTwelveSelectedFifthAncestors t L H d) :
    SixteenTwelveLowerSixthAncestors t L H d := by
  exact @Actual196HighFourthThirteenSeventeenHistory.refine_sixteen_twelve_lower_sixth
    t L H d old
#print axioms Actual196HighFourthThirteenSeventeenHistory.refine_sixteen_twelve_lower_sixth

#check @Actual196HighFourthThirteenSeventeenHistory.refine_high_fourth_lower_sixth
example
    (t L b p : Nat) (d : Nat → Nat)
    (old : HighFourthSelectedFifthHistory t L b p d) :
    HighFourthLowerSixthHistory t L b p d := by
  exact @Actual196HighFourthThirteenSeventeenHistory.refine_high_fourth_lower_sixth
    t L b p d old
#print axioms Actual196HighFourthThirteenSeventeenHistory.refine_high_fourth_lower_sixth

#check @Actual196HighFourthThirteenSeventeenHistory.actual_fifteen_zero_seven_high_fourth_lower_sixth
example
    (t L b p : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hb : b<2) (hpbit : p<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[15,0,7,15,14,7+b+9*p]) :
    HighFourthLowerSixthHistory t L b p d := by
  exact @Actual196HighFourthThirteenSeventeenHistory.actual_fifteen_zero_seven_high_fourth_lower_sixth
    t L b p d hL hb hpbit hd hp
#print axioms Actual196HighFourthThirteenSeventeenHistory.actual_fifteen_zero_seven_high_fourth_lower_sixth


#check @Actual196HighFourthThirteenSeventeenHistory.refine_sixteen_twelve_lower_sixth
#check @Actual196HighFourthThirteenSeventeenHistory.refine_high_fourth_lower_sixth
#check @Actual196HighFourthThirteenSeventeenHistory.actual_fifteen_zero_seven_high_fourth_lower_sixth
