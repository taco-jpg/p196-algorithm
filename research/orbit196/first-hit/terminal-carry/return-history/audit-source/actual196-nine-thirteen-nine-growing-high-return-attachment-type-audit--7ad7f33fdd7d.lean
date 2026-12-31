import P196.Actual196NineThirteenNineGrowingHighReturnAttachment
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
open Actual196NineThirteenNineGrowingSecondBitHistory
open Actual196NineThirteenNineGrowingSecondBitAttachment
open Actual196NineThirteenNineGrowingHighReturnHistory
open Actual196NineThirteenNineGrowingHighReturnAttachment

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196NineThirteenNineGrowingHighReturnAttachment.refine_first_p_high_sixth_growing_high_return
example
    (t L v : Nat) (d : Nat → Nat)
    (old : FirstPHighSixthGrowingSecondBitHistory t L v d) :
    FirstPHighSixthGrowingHighReturnHistory t L v d :=
  Actual196NineThirteenNineGrowingHighReturnAttachment.refine_first_p_high_sixth_growing_high_return t L v d old
#print axioms Actual196NineThirteenNineGrowingHighReturnAttachment.refine_first_p_high_sixth_growing_high_return

#check @Actual196NineThirteenNineGrowingHighReturnAttachment.first_p_high_sixth_growing_high_return_preserves
example
    (t L v : Nat) (d : Nat → Nat)
    (h : FirstPHighSixthGrowingHighReturnHistory t L v d) :
    FirstPHighSixthGrowingSecondBitHistory t L v d :=
  Actual196NineThirteenNineGrowingHighReturnAttachment.first_p_high_sixth_growing_high_return_preserves t L v d h
#print axioms Actual196NineThirteenNineGrowingHighReturnAttachment.first_p_high_sixth_growing_high_return_preserves

#check @Actual196NineThirteenNineGrowingHighReturnAttachment.actual_ten_three_four_zero_sixth_growing_high_return
example
    (t L v : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hv : v<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[10,3,4,0,5,11+v]) :
    FirstPHighSixthGrowingHighReturnHistory t L v d :=
  Actual196NineThirteenNineGrowingHighReturnAttachment.actual_ten_three_four_zero_sixth_growing_high_return t L v d hL hv hd hp
#print axioms Actual196NineThirteenNineGrowingHighReturnAttachment.actual_ten_three_four_zero_sixth_growing_high_return

#check @Actual196NineThirteenNineGrowingHighReturnAttachment.refine_first_p_high_sixth_growing_high_return
#check @Actual196NineThirteenNineGrowingHighReturnAttachment.first_p_high_sixth_growing_high_return_preserves
#check @Actual196NineThirteenNineGrowingHighReturnAttachment.actual_ten_three_four_zero_sixth_growing_high_return
