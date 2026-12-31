import P196.Actual196C2BOneOriginalTerminalIncoming

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FourteenSourceEighteenZeroReturn
open Actual196C2BOneJZeroPositiveActualBoundary
open Actual196C2BOneTerminalZeroIncoming
open Actual196C2BOneOriginalTerminalIncoming

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L j u : Nat) (r : Nat → Nat)
    (old : OriginalGrowingSixthHistory t L j u r) :
    OriginalGrowingTerminalIncomingHistory t L j u r :=
  Actual196C2BOneOriginalTerminalIncoming.refine_original_growing_terminal_incoming t L j u r old

example
    (t L j u : Nat) (r : Nat → Nat)
    (h : OriginalGrowingTerminalIncomingHistory t L j u r) :
    OriginalGrowingSixthHistory t L j u r :=
  Actual196C2BOneOriginalTerminalIncoming.original_terminal_incoming_preserves_sixth_history t L j u r h

#check @Actual196C2BOneOriginalTerminalIncoming.refine_original_growing_terminal_incoming
#print axioms Actual196C2BOneOriginalTerminalIncoming.refine_original_growing_terminal_incoming
#check @Actual196C2BOneOriginalTerminalIncoming.original_terminal_incoming_preserves_sixth_history
#print axioms Actual196C2BOneOriginalTerminalIncoming.original_terminal_incoming_preserves_sixth_history

#check @Actual196C2BOneOriginalTerminalIncoming.refine_original_growing_terminal_incoming
#check @Actual196C2BOneOriginalTerminalIncoming.original_terminal_incoming_preserves_sixth_history
