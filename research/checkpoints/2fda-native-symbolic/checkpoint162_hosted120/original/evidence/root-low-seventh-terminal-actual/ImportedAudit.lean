import P196.Actual196C2BOneLowSeventhTerminalActual

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196C2BOneSameCOriginalSuccessor
open Actual196C2BOneLowSeventhTerminalCoupling

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀
    (t L N M V K W v : Nat) (e a p c s : Nat → Nat)
    (_ : FirstGrowingActualFrame t L N M V v e a p c)
    (_ : OriginalFifthActualSuccessorHistory t K W s)
    (_ : v=0) (_ : columnSum c V 6=9)
    (_ : columnSum c V 7=12 ∨ columnSum c V 7=13) ,
columnSum s W 5=7 ∧ ∃ r : Nat → Nat,
      Canonical (orbit 196 (t+6)) r V ∧
      wordPrefix (columnSum r V) 7=[9,14,18,16,4,3,0] :=
  @Actual196C2BOneLowSeventhTerminalActual.actual_original_low_seventh_terminal

#check @Actual196C2BOneLowSeventhTerminalActual.actual_original_low_seventh_terminal
#print axioms Actual196C2BOneLowSeventhTerminalActual.actual_original_low_seventh_terminal

#check @Actual196C2BOneLowSeventhTerminalActual.actual_original_low_seventh_terminal
