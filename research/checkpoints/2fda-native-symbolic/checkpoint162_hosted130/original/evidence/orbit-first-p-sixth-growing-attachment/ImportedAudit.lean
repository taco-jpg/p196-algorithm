import P196.Actual196NineThirteenNineZeroSixthGrowingAttachment

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FourSixteenFourteenNineHighSixthEarlier
open Actual196NineThirteenNineIncoming
open Actual196NineThirteenNineHighBit
open Actual196NineThirteenNineHighSixthEarlier
open Actual196TenThreeFourZeroHighSixthGrowingHistory
open Actual196TenThreeFourZeroHighSixthHighBit
open Actual196TenThreeFourZeroHighSixthEarlier
open Actual196NineThirteenNineSixthZero
open Actual196NineThirteenNineZeroSixthEarlier
open Actual196NineThirteenNineZeroSixthGrowing
open Actual196NineThirteenNineZeroSixthGrowingAttachment

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L v : Nat) (d : Nat → Nat) (hv : v<2)
    (old : FirstPHighSixthZeroHistory t L v d) :
    FirstPHighSixthZeroGrowingHistory t L v d := by
  exact Actual196NineThirteenNineZeroSixthGrowingAttachment.refine_first_p_high_sixth_growing t L v d hv old

example
    (t L v : Nat) (d : Nat → Nat)
    (h : FirstPHighSixthZeroGrowingHistory t L v d) :
    FirstPHighSixthZeroHistory t L v d := by
  exact Actual196NineThirteenNineZeroSixthGrowingAttachment.first_p_high_sixth_growing_preserves t L v d h

example
    (t L v : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hv : v<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[10,3,4,0,5,11+v]) :
    FirstPHighSixthZeroGrowingHistory t L v d := by
  exact Actual196NineThirteenNineZeroSixthGrowingAttachment.actual_ten_three_four_zero_sixth_growing t L v d hL hv hd hp

#check Actual196NineThirteenNineZeroSixthGrowingAttachment.refine_first_p_high_sixth_growing
#print axioms Actual196NineThirteenNineZeroSixthGrowingAttachment.refine_first_p_high_sixth_growing
#check Actual196NineThirteenNineZeroSixthGrowingAttachment.first_p_high_sixth_growing_preserves
#print axioms Actual196NineThirteenNineZeroSixthGrowingAttachment.first_p_high_sixth_growing_preserves
#check Actual196NineThirteenNineZeroSixthGrowingAttachment.actual_ten_three_four_zero_sixth_growing
#print axioms Actual196NineThirteenNineZeroSixthGrowingAttachment.actual_ten_three_four_zero_sixth_growing

#check @Actual196NineThirteenNineZeroSixthGrowingAttachment.refine_first_p_high_sixth_growing
#check @Actual196NineThirteenNineZeroSixthGrowingAttachment.first_p_high_sixth_growing_preserves
#check @Actual196NineThirteenNineZeroSixthGrowingAttachment.actual_ten_three_four_zero_sixth_growing
