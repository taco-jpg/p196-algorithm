import P196.Actual196C2BOneOriginalTerminalSevenPrefix

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroPositiveBoundaryCoupling
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (V W : Nat) (C B D R S : Nat → Nat)
    (history : OriginalJZeroSuccessorFrame V W C B D R S)
    (hc6 : C 6=9) :
    wordPrefix S 7=[10,4,14,16,11,7,3] ∨
    wordPrefix S 7=[10,4,14,16,11,8,5] ∨
    wordPrefix S 7=[10,4,14,16,11,8,6] :=
  @Actual196C2BOneOriginalTerminalSevenPrefix.original_nine_terminal_seven_prefix V W C B D R S history hc6

#check @Actual196C2BOneOriginalTerminalSevenPrefix.original_nine_terminal_seven_prefix
#print axioms Actual196C2BOneOriginalTerminalSevenPrefix.original_nine_terminal_seven_prefix

example
    (t L N M V K W v : Nat) (e a p c s : Nat → Nat)
    (actual : FirstGrowingActualFrame t L N M V v e a p c)
    (original : OriginalFifthActualSuccessorHistory t K W s)
    (hv : v=0) (hc6 : columnSum c V 6=9) :
    Canonical (orbit 196 (t+7)) s W ∧
    (wordPrefix (columnSum s W) 7=[10,4,14,16,11,7,3] ∨
     wordPrefix (columnSum s W) 7=[10,4,14,16,11,8,5] ∨
     wordPrefix (columnSum s W) 7=[10,4,14,16,11,8,6]) :=
  @Actual196C2BOneOriginalTerminalSevenPrefix.actual_nine_terminal_seven_prefix t L N M V K W v e a p c s actual original hv hc6

#check @Actual196C2BOneOriginalTerminalSevenPrefix.actual_nine_terminal_seven_prefix
#print axioms Actual196C2BOneOriginalTerminalSevenPrefix.actual_nine_terminal_seven_prefix


#check @Actual196C2BOneOriginalTerminalSevenPrefix.original_nine_terminal_seven_prefix
#check @Actual196C2BOneOriginalTerminalSevenPrefix.actual_nine_terminal_seven_prefix
