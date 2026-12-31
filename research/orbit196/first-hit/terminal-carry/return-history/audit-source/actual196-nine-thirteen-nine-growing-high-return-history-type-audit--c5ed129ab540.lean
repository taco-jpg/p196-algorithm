import P196.Actual196NineThirteenNineGrowingHighReturnHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196NineThirteenNineIncoming
open Actual196NineThirteenNineHighSixthEarlier
open Actual196FourSixteenFourteenNineHighSixthEarlier
open Actual196NineThirteenNineZeroSixthEarlier
open Actual196NineThirteenNineZeroSixthGrowing
open Actual196EighteenFourThirteenGrowingRefinement
open Actual196NineThirteenNineGrowingSecondBitHistory
open Actual196EighteenThirteenFiveForcedReturn
open Actual196NineThirteenNineGrowingHighReturnHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196NineThirteenNineGrowingHighReturnHistory.refine_nine_thirteen_nine_growing_high_return
example
    (t L v s : Nat) (d : Nat → Nat)
    (old : NineThirteenNineGrowingSecondBitHistory t L v s d) :
    NineThirteenNineGrowingHighReturnHistory t L v s d :=
  Actual196NineThirteenNineGrowingHighReturnHistory.refine_nine_thirteen_nine_growing_high_return t L v s d old
#print axioms Actual196NineThirteenNineGrowingHighReturnHistory.refine_nine_thirteen_nine_growing_high_return

#check @Actual196NineThirteenNineGrowingHighReturnHistory.nine_thirteen_nine_growing_high_return_preserves
example
    (t L v s : Nat) (d : Nat → Nat)
    (h : NineThirteenNineGrowingHighReturnHistory t L v s d) :
    NineThirteenNineGrowingSecondBitHistory t L v s d :=
  Actual196NineThirteenNineGrowingHighReturnHistory.nine_thirteen_nine_growing_high_return_preserves t L v s d h
#print axioms Actual196NineThirteenNineGrowingHighReturnHistory.nine_thirteen_nine_growing_high_return_preserves

#check @Actual196NineThirteenNineGrowingHighReturnHistory.actual_nine_thirteen_nine_growing_high_return_history
example
    (t L v : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hv : v<2) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[9,13,9,9,14,6+v]) :
    NineThirteenNineGrowingHighReturnHistory t L v 0 d :=
  Actual196NineThirteenNineGrowingHighReturnHistory.actual_nine_thirteen_nine_growing_high_return_history t L v d hL hv hd hp
#print axioms Actual196NineThirteenNineGrowingHighReturnHistory.actual_nine_thirteen_nine_growing_high_return_history

#check @Actual196NineThirteenNineGrowingHighReturnHistory.refine_nine_thirteen_nine_growing_high_return
#check @Actual196NineThirteenNineGrowingHighReturnHistory.nine_thirteen_nine_growing_high_return_preserves
#check @Actual196NineThirteenNineGrowingHighReturnHistory.actual_nine_thirteen_nine_growing_high_return_history
