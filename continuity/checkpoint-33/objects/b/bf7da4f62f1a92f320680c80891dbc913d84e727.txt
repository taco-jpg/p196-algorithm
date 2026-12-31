import P196.Actual196C2BOneTerminalAOneRestrictedHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196C2BOneTerminalIncomingCore
open Actual196C2BOneTerminalAOneRestrictedHistory

example
    (t L v : Nat) (d : Nat → Nat) (hv : v<2)
    (old : OneFourSevenFourGrowingHistory t L 0 (7+v) d) :
    AOneRestrictedIncomingHistory t L v d := by
  exact Actual196C2BOneTerminalAOneRestrictedHistory.refine_aone_restricted_incoming t L v d hv old

example
    (t L v : Nat) (d : Nat → Nat)
    (h : AOneRestrictedIncomingHistory t L v d) :
    OneFourSevenFourGrowingHistory t L 0 (7+v) d := by
  exact Actual196C2BOneTerminalAOneRestrictedHistory.aone_restricted_incoming_preserves t L v d h

example
    (t L v : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hv : v<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[1,4,7,4,5,7+v]) :
    AOneRestrictedIncomingHistory t L v d := by
  exact Actual196C2BOneTerminalAOneRestrictedHistory.actual_aone_restricted_incoming t L v d hL hv hd hp

#print axioms Actual196C2BOneTerminalAOneRestrictedHistory.refine_aone_restricted_incoming
#print axioms Actual196C2BOneTerminalAOneRestrictedHistory.aone_restricted_incoming_preserves
#print axioms Actual196C2BOneTerminalAOneRestrictedHistory.actual_aone_restricted_incoming

#check @Actual196C2BOneTerminalAOneRestrictedHistory.refine_aone_restricted_incoming
#check @Actual196C2BOneTerminalAOneRestrictedHistory.aone_restricted_incoming_preserves
#check @Actual196C2BOneTerminalAOneRestrictedHistory.actual_aone_restricted_incoming
