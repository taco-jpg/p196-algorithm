import P196.Actual196C2BOneOriginalTerminalGrowingHighReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FourteenSourceEighteenZeroReturn
open Actual196TenThreeFourZeroHighSixthGrowingHistory
open Actual196C2BOneTerminalIncomingCore
open Actual196C2BOneTerminalZeroIncoming
open Actual196C2BOneJZeroPositiveActualBoundary
open Actual196C2BOneOriginalTerminalIncoming
open Actual196NineThirteenNineSixthZero
open Actual196C2BOneOriginalTerminalSixthZero
open Actual196NineThirteenNineZeroSixthGrowingAttachment
open Actual196C2BOneOriginalTerminalSixthGrowing
open Actual196NineThirteenNineGrowingSecondBitAttachment
open Actual196C2BOneOriginalTerminalGrowingSecondBit
open Actual196NineThirteenNineGrowingHighReturnAttachment
open Actual196C2BOneOriginalTerminalGrowingHighReturn

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196C2BOneOriginalTerminalGrowingHighReturn.refine_one_four_seven_four_growing_high_return
example
    (t L v : Nat) (d : Nat → Nat)
    (old : OneFourSevenFourGrowingSecondBitHistory t L v d) :
    OneFourSevenFourGrowingHighReturnHistory t L v d :=
  Actual196C2BOneOriginalTerminalGrowingHighReturn.refine_one_four_seven_four_growing_high_return t L v d old
#print axioms Actual196C2BOneOriginalTerminalGrowingHighReturn.refine_one_four_seven_four_growing_high_return

#check @Actual196C2BOneOriginalTerminalGrowingHighReturn.one_four_seven_four_growing_high_return_preserves
example
    (t L v : Nat) (d : Nat → Nat)
    (h : OneFourSevenFourGrowingHighReturnHistory t L v d) :
    OneFourSevenFourGrowingSecondBitHistory t L v d :=
  Actual196C2BOneOriginalTerminalGrowingHighReturn.one_four_seven_four_growing_high_return_preserves t L v d h
#print axioms Actual196C2BOneOriginalTerminalGrowingHighReturn.one_four_seven_four_growing_high_return_preserves

#check @Actual196C2BOneOriginalTerminalGrowingHighReturn.actual_one_four_seven_four_growing_high_return
example
    (t L v : Nat) (d : Nat → Nat)
    (hL : 8≤L) (hv : v<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[1,4,7,4,5,7+v]) :
    OneFourSevenFourGrowingHighReturnHistory t L v d :=
  Actual196C2BOneOriginalTerminalGrowingHighReturn.actual_one_four_seven_four_growing_high_return t L v d hL hv hd hp
#print axioms Actual196C2BOneOriginalTerminalGrowingHighReturn.actual_one_four_seven_four_growing_high_return

#check @Actual196C2BOneOriginalTerminalGrowingHighReturn.refine_original_growing_high_return
example
    (t L j u : Nat) (r : Nat → Nat)
    (old : OriginalGrowingSecondBitHistory t L j u r) :
    OriginalGrowingHighReturnHistory t L j u r :=
  Actual196C2BOneOriginalTerminalGrowingHighReturn.refine_original_growing_high_return t L j u r old
#print axioms Actual196C2BOneOriginalTerminalGrowingHighReturn.refine_original_growing_high_return

#check @Actual196C2BOneOriginalTerminalGrowingHighReturn.original_growing_high_return_preserves
example
    (t L j u : Nat) (r : Nat → Nat)
    (h : OriginalGrowingHighReturnHistory t L j u r) :
    OriginalGrowingSecondBitHistory t L j u r :=
  Actual196C2BOneOriginalTerminalGrowingHighReturn.original_growing_high_return_preserves t L j u r h
#print axioms Actual196C2BOneOriginalTerminalGrowingHighReturn.original_growing_high_return_preserves

#check @Actual196C2BOneOriginalTerminalGrowingHighReturn.original_growing_high_return_from_sixth_history
example
    (t L j u : Nat) (r : Nat → Nat)
    (old : OriginalGrowingSixthHistory t L j u r) :
    OriginalGrowingHighReturnHistory t L j u r :=
  Actual196C2BOneOriginalTerminalGrowingHighReturn.original_growing_high_return_from_sixth_history t L j u r old
#print axioms Actual196C2BOneOriginalTerminalGrowingHighReturn.original_growing_high_return_from_sixth_history

#check @Actual196C2BOneOriginalTerminalGrowingHighReturn.refine_one_four_seven_four_growing_high_return
#check @Actual196C2BOneOriginalTerminalGrowingHighReturn.one_four_seven_four_growing_high_return_preserves
#check @Actual196C2BOneOriginalTerminalGrowingHighReturn.actual_one_four_seven_four_growing_high_return
#check @Actual196C2BOneOriginalTerminalGrowingHighReturn.refine_original_growing_high_return
#check @Actual196C2BOneOriginalTerminalGrowingHighReturn.original_growing_high_return_preserves
#check @Actual196C2BOneOriginalTerminalGrowingHighReturn.original_growing_high_return_from_sixth_history
