import P196.Actual196C2BOneOriginalTerminalHighReturnSuccessor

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
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196C2BOneGrowingHighReturnOriginalSuccessor
open Actual196C2BOneOriginalTerminalHighReturnSuccessor

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L R W v : Nat) (d s : Nat → Nat)
    (old : OneFourSevenFourActualHighReturnHistory t L v d)
    (hsuccessor : ∀ tau, t+4=tau+7 →
      OriginalFifthActualSuccessorHistory tau R W s) :
    OneFourSevenFourActualSuccessorHistory t L R W v d s := by
  exact Actual196C2BOneOriginalTerminalHighReturnSuccessor.refine_one_four_seven_four_actual_successor t L R W v d s old hsuccessor

#check @Actual196C2BOneOriginalTerminalHighReturnSuccessor.refine_one_four_seven_four_actual_successor
#print axioms Actual196C2BOneOriginalTerminalHighReturnSuccessor.refine_one_four_seven_four_actual_successor

example
    (t L R W v : Nat) (d s : Nat → Nat)
    (h : OneFourSevenFourActualSuccessorHistory t L R W v d s) :
    OneFourSevenFourActualHighReturnHistory t L v d := by
  exact Actual196C2BOneOriginalTerminalHighReturnSuccessor.one_four_seven_four_actual_successor_preserves t L R W v d s h

#check @Actual196C2BOneOriginalTerminalHighReturnSuccessor.one_four_seven_four_actual_successor_preserves
#print axioms Actual196C2BOneOriginalTerminalHighReturnSuccessor.one_four_seven_four_actual_successor_preserves

example
    (t L W j u : Nat) (r s : Nat → Nat)
    (old : OriginalGrowingActualHighReturnHistory t L j u r)
    (hsuccessor : ∀ tau, t+1=tau+7 →
      OriginalFifthActualSuccessorHistory tau L W s) :
    OriginalGrowingActualSuccessorHistory t L W j u r s := by
  exact Actual196C2BOneOriginalTerminalHighReturnSuccessor.refine_original_growing_actual_successor t L W j u r s old hsuccessor

#check @Actual196C2BOneOriginalTerminalHighReturnSuccessor.refine_original_growing_actual_successor
#print axioms Actual196C2BOneOriginalTerminalHighReturnSuccessor.refine_original_growing_actual_successor

example
    (t L W j u : Nat) (r s : Nat → Nat)
    (h : OriginalGrowingActualSuccessorHistory t L W j u r s) :
    OriginalGrowingActualHighReturnHistory t L j u r := by
  exact Actual196C2BOneOriginalTerminalHighReturnSuccessor.original_growing_actual_successor_preserves t L W j u r s h

#check @Actual196C2BOneOriginalTerminalHighReturnSuccessor.original_growing_actual_successor_preserves
#print axioms Actual196C2BOneOriginalTerminalHighReturnSuccessor.original_growing_actual_successor_preserves

#check @Actual196C2BOneOriginalTerminalHighReturnSuccessor.refine_one_four_seven_four_actual_successor
#check @Actual196C2BOneOriginalTerminalHighReturnSuccessor.one_four_seven_four_actual_successor_preserves
#check @Actual196C2BOneOriginalTerminalHighReturnSuccessor.refine_original_growing_actual_successor
#check @Actual196C2BOneOriginalTerminalHighReturnSuccessor.original_growing_actual_successor_preserves
