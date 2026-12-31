import P196.Actual196C2BOneOriginalTerminalNextColumn

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroPositiveBoundaryCoupling
open Actual196C2BOneEarlierFifthSuccessorScalar
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196C2BOneSameCOriginalSuccessor
open Actual196C2BOneOriginalTerminalNextColumn

set_option autoImplicit false
set_option Elab.async false
set_option pp.all true
set_option pp.deepTerms true
set_option pp.maxSteps 10000000

example : ∀ (V W : Nat) (C B D R S : Nat → Nat)
    (_history : OriginalJZeroSuccessorFrame V W C B D R S)
    (_hc6 : C 6=9),
    (S 5=7 ∧ R 5=3 ∧ R 6=0 ∧ S 6=3) ∨
    (S 5=8 ∧ R 5=4 ∧ ((R 6=1 ∧ S 6=5) ∨ (R 6=2 ∧ S 6=6))) := @Actual196C2BOneOriginalTerminalNextColumn.original_nine_terminal_next_cases

#print Actual196C2BOneOriginalTerminalNextColumn.original_nine_terminal_next_cases
#print axioms Actual196C2BOneOriginalTerminalNextColumn.original_nine_terminal_next_cases

example : ∀ (t L N M V K W v : Nat) (e a p c s : Nat → Nat)
    (_actual : FirstGrowingActualFrame t L N M V v e a p c)
    (_original : OriginalFifthActualSuccessorHistory t K W s)
    (_hv : v=0) (_hc6 : columnSum c V 6=9),
    (columnSum s W 5=7 ∧ columnSum s W 6=3) ∨
    (columnSum s W 5=8 ∧ (columnSum s W 6=5 ∨ columnSum s W 6=6)) := @Actual196C2BOneOriginalTerminalNextColumn.actual_nine_terminal_next_cases

#print Actual196C2BOneOriginalTerminalNextColumn.actual_nine_terminal_next_cases
#print axioms Actual196C2BOneOriginalTerminalNextColumn.actual_nine_terminal_next_cases


#check @Actual196C2BOneOriginalTerminalNextColumn.original_nine_terminal_next_cases
#check @Actual196C2BOneOriginalTerminalNextColumn.actual_nine_terminal_next_cases
