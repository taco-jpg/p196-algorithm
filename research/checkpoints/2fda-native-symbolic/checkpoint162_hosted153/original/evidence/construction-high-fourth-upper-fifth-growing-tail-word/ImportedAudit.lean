import P196.Actual196HighFourthUpperFifthGrowingTail

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196FifteenZeroSevenHighFourthUpperFifthAncestry
open Actual196OneEightFourteenFourteenFifthBound

open Actual196HighFourthUpperFifthTailRestriction
open Actual196FiveFourteenNineNineGrowingRestriction

open Actual196HighFourthUpperFifthGrowingTail

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196HighFourthUpperFifthGrowingTail.refine_five_fourteen_genuine_growing_tail
example
    (t L : Nat) (d : Nat → Nat)
    (old : FiveFourteenUpperFifthTailIncomingHistory t L d)
    (hL : 6≤L)
    (hp : wordPrefix (columnSum d L) 4=[5,14,9,9]) :
    FiveFourteenGenuineGrowingTailHistory t L d := by
  exact @Actual196HighFourthUpperFifthGrowingTail.refine_five_fourteen_genuine_growing_tail t L d old hL hp
#print axioms Actual196HighFourthUpperFifthGrowingTail.refine_five_fourteen_genuine_growing_tail

#check @Actual196HighFourthUpperFifthGrowingTail.refine_sixteen_twelve_high_sixth_growing_tail
example
    (t L H : Nat) (d : Nat → Nat)
    (old : SixteenTwelveHighSixthActualAncestors t L H d) :
    SixteenTwelveHighSixthGrowingTailAncestors t L H d := by
  exact @Actual196HighFourthUpperFifthGrowingTail.refine_sixteen_twelve_high_sixth_growing_tail t L H d old
#print axioms Actual196HighFourthUpperFifthGrowingTail.refine_sixteen_twelve_high_sixth_growing_tail

#check @Actual196HighFourthUpperFifthGrowingTail.refine_high_fourth_upper_fifth_growing_tail
example
    (t L b p : Nat) (d : Nat → Nat)
    (old : HighFourthUpperFifthTailHistory t L b p d) :
    HighFourthUpperFifthGrowingTailHistory t L b p d := by
  exact @Actual196HighFourthUpperFifthGrowingTail.refine_high_fourth_upper_fifth_growing_tail t L b p d old
#print axioms Actual196HighFourthUpperFifthGrowingTail.refine_high_fourth_upper_fifth_growing_tail

#check @Actual196HighFourthUpperFifthGrowingTail.actual_fifteen_zero_seven_high_fourth_growing_tail
example
    (t L b p : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hb : b<2) (hpbit : p<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[15,0,7,15,14,7+b+9*p]) :
    HighFourthUpperFifthGrowingTailHistory t L b p d := by
  exact @Actual196HighFourthUpperFifthGrowingTail.actual_fifteen_zero_seven_high_fourth_growing_tail t L b p d hL hb hpbit hd hp
#print axioms Actual196HighFourthUpperFifthGrowingTail.actual_fifteen_zero_seven_high_fourth_growing_tail


#check @Actual196HighFourthUpperFifthGrowingTail.refine_five_fourteen_genuine_growing_tail
#check @Actual196HighFourthUpperFifthGrowingTail.refine_sixteen_twelve_high_sixth_growing_tail
#check @Actual196HighFourthUpperFifthGrowingTail.refine_high_fourth_upper_fifth_growing_tail
#check @Actual196HighFourthUpperFifthGrowingTail.actual_fifteen_zero_seven_high_fourth_growing_tail
