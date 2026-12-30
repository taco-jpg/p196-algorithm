import P196.Direct196Overflow.AZeroThirteenthIncomingActual

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open SevenColumn.Certificate Agent124.CodeCert Agent124.Forward
open Direct196Overflow.AZeroTenthLateAncestry
open Direct196Overflow.AZeroTwelfthIncomingActual
open Direct196Overflow.AZeroThirteenthIncomingActual
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example :
    lookupC Agent124.FwdW3.fset (wordCode [1,3,13]) = none ∧
    lookupC Agent124.FwdW3.fset (wordCode [11,14,2]) = none ∧
    lookupC Agent124.FwdW3.fset (wordCode [11,14,11]) = none := by
  exact Direct196Overflow.AZeroThirteenthIncomingActual.thirteenth_excluded_prefixes

example
    (s J : Nat) (v p r z u a b : Nat → Nat) (U V W : Nat)
    (hAge : 107 ≤ s) (hT : TwelfthFront s J v p r z u a b U V W) :
    ∃ (c : Nat → Nat) (K : Nat),
      ThirteenthFront s J v p r z u a b c U V W K := by
  exact Direct196Overflow.AZeroThirteenthIncomingActual.late_actual_thirteenth_from_twelfth
    s J v p r z u a b U V W hAge hT

example
    (s J : Nat) (v p r z u a : Nat → Nat) (U V : Nat)
    (hAge : 107 ≤ s) (hE : EleventhFront s J v p r z u a U V) :
    ∃ (b : Nat → Nat) (W : Nat) (c : Nat → Nat) (K : Nat),
      ThirteenthFront s J v p r z u a b c U V W K := by
  exact Direct196Overflow.AZeroThirteenthIncomingActual.late_actual_thirteenth_from_eleventh
    s J v p r z u a U V hAge hE

#print axioms Direct196Overflow.AZeroThirteenthIncomingActual.thirteenth_excluded_prefixes
#print axioms Direct196Overflow.AZeroThirteenthIncomingActual.late_actual_thirteenth_from_twelfth
#print axioms Direct196Overflow.AZeroThirteenthIncomingActual.late_actual_thirteenth_from_eleventh
