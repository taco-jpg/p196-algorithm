import P196.Actual196NineThirteenNineGrowingSecondBitHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196NineThirteenNineIncoming
open Actual196NineThirteenNineHighSixthEarlier
open Actual196FourSixteenFourteenNineHighSixthEarlier
open Actual196NineThirteenNineZeroSixthEarlier
open Actual196NineThirteenNineZeroSixthGrowing
open Actual196EighteenFourThirteenGrowingRefinement
open Actual196NineThirteenNineGrowingSecondBitHistory

example
    (t L v s : Nat) (d : Nat → Nat) (hv : v<2)
    (old : NineThirteenNineZeroSixthGrowingHistory t L v s d) :
    NineThirteenNineGrowingSecondBitHistory t L v s d :=
  Actual196NineThirteenNineGrowingSecondBitHistory.refine_nine_thirteen_nine_growing_second_bit t L v s d hv old

example
    (t L v s : Nat) (d : Nat → Nat)
    (h : NineThirteenNineGrowingSecondBitHistory t L v s d) :
    NineThirteenNineZeroSixthGrowingHistory t L v s d :=
  Actual196NineThirteenNineGrowingSecondBitHistory.nine_thirteen_nine_growing_second_bit_preserves t L v s d h

example
    (t L v : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hv : v<2) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[9,13,9,9,14,6+v]) :
    NineThirteenNineGrowingSecondBitHistory t L v 0 d :=
  Actual196NineThirteenNineGrowingSecondBitHistory.actual_nine_thirteen_nine_growing_second_bit_history t L v d hL hv hd hp

#check @Actual196NineThirteenNineGrowingSecondBitHistory.refine_nine_thirteen_nine_growing_second_bit
#print axioms Actual196NineThirteenNineGrowingSecondBitHistory.refine_nine_thirteen_nine_growing_second_bit
#check @Actual196NineThirteenNineGrowingSecondBitHistory.nine_thirteen_nine_growing_second_bit_preserves
#print axioms Actual196NineThirteenNineGrowingSecondBitHistory.nine_thirteen_nine_growing_second_bit_preserves
#check @Actual196NineThirteenNineGrowingSecondBitHistory.actual_nine_thirteen_nine_growing_second_bit_history
#print axioms Actual196NineThirteenNineGrowingSecondBitHistory.actual_nine_thirteen_nine_growing_second_bit_history

#check @Actual196NineThirteenNineGrowingSecondBitHistory.refine_nine_thirteen_nine_growing_second_bit
#check @Actual196NineThirteenNineGrowingSecondBitHistory.nine_thirteen_nine_growing_second_bit_preserves
#check @Actual196NineThirteenNineGrowingSecondBitHistory.actual_nine_thirteen_nine_growing_second_bit_history
