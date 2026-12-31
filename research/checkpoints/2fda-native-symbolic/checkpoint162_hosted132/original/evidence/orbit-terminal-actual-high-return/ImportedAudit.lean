import P196.Actual196C2BOneOriginalTerminalActualHighReturn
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
open Actual196C2BOneGrowingHighReturnActualFrame
open Actual196C2BOneOriginalTerminalActualHighReturn

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196C2BOneOriginalTerminalActualHighReturn.refine_one_four_seven_four_actual_high_return
example
    (t L v : Nat) (d : Nat → Nat)
    (hd : Canonical (orbit 196 t) d L)
    (hpC : wordPrefix (columnSum d L) 6=[1,4,7,4,5,7+v])
    (hCback : DecimalDigits.carry (columnSum d L) (L-6)=1)
    (old : OneFourSevenFourGrowingHighReturnHistory t L v d) :
    OneFourSevenFourActualHighReturnHistory t L v d :=
  Actual196C2BOneOriginalTerminalActualHighReturn.refine_one_four_seven_four_actual_high_return t L v d hd hpC hCback old
#print axioms Actual196C2BOneOriginalTerminalActualHighReturn.refine_one_four_seven_four_actual_high_return

#check @Actual196C2BOneOriginalTerminalActualHighReturn.one_four_seven_four_actual_high_return_preserves
example
    (t L v : Nat) (d : Nat → Nat)
    (h : OneFourSevenFourActualHighReturnHistory t L v d) :
    OneFourSevenFourGrowingHighReturnHistory t L v d :=
  Actual196C2BOneOriginalTerminalActualHighReturn.one_four_seven_four_actual_high_return_preserves t L v d h
#print axioms Actual196C2BOneOriginalTerminalActualHighReturn.one_four_seven_four_actual_high_return_preserves

#check @Actual196C2BOneOriginalTerminalActualHighReturn.refine_original_growing_actual_high_return
example
    (t L j u : Nat) (r : Nat → Nat)
    (old : OriginalGrowingHighReturnHistory t L j u r) :
    OriginalGrowingActualHighReturnHistory t L j u r :=
  Actual196C2BOneOriginalTerminalActualHighReturn.refine_original_growing_actual_high_return t L j u r old
#print axioms Actual196C2BOneOriginalTerminalActualHighReturn.refine_original_growing_actual_high_return

#check @Actual196C2BOneOriginalTerminalActualHighReturn.original_growing_actual_high_return_preserves
example
    (t L j u : Nat) (r : Nat → Nat)
    (h : OriginalGrowingActualHighReturnHistory t L j u r) :
    OriginalGrowingHighReturnHistory t L j u r :=
  Actual196C2BOneOriginalTerminalActualHighReturn.original_growing_actual_high_return_preserves t L j u r h
#print axioms Actual196C2BOneOriginalTerminalActualHighReturn.original_growing_actual_high_return_preserves

#check @Actual196C2BOneOriginalTerminalActualHighReturn.original_growing_actual_high_return_from_sixth_history
example
    (t L j u : Nat) (r : Nat → Nat)
    (old : OriginalGrowingSixthHistory t L j u r) :
    OriginalGrowingActualHighReturnHistory t L j u r :=
  Actual196C2BOneOriginalTerminalActualHighReturn.original_growing_actual_high_return_from_sixth_history t L j u r old
#print axioms Actual196C2BOneOriginalTerminalActualHighReturn.original_growing_actual_high_return_from_sixth_history

#check @Actual196C2BOneOriginalTerminalActualHighReturn.refine_one_four_seven_four_actual_high_return
#check @Actual196C2BOneOriginalTerminalActualHighReturn.one_four_seven_four_actual_high_return_preserves
#check @Actual196C2BOneOriginalTerminalActualHighReturn.refine_original_growing_actual_high_return
#check @Actual196C2BOneOriginalTerminalActualHighReturn.original_growing_actual_high_return_preserves
#check @Actual196C2BOneOriginalTerminalActualHighReturn.original_growing_actual_high_return_from_sixth_history
