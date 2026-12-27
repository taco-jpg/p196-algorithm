import P196.Direct196Overflow.AZeroTwelfthGrowingRayExclusion
set_option autoImplicit false
set_option Elab.async false
open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open OverflowCarryNormalization
open Direct196Nongrowth.KOneEighteenPredecessor
open Direct196Overflow.AZeroTenthLateAncestry
open Direct196Overflow.AZeroTwelfthIncomingActual
open Direct196Overflow.AZeroTwelfthGrowingRayExclusion

example
    (s J : Nat) (v p r z u a b : Nat → Nat) (U V W : Nat)
    (hT : TwelfthFront s J v p r z u a b U V W) :
    TwelfthFront s J v p r z u a b U V W ∧
      carry (columnSum b W) W = 0 ∧ W = V := by
  exact twelfth_front_nongrowing s J v p r z u a b U V W hT

example
    (s J : Nat) (v p r z u a : Nat → Nat) (U V : Nat)
    (hs : 6 ≤ s) (hE : EleventhFront s J v p r z u a U V) :
    ∃ (b : Nat → Nat) (W : Nat),
      TwelfthFront s J v p r z u a b U V W ∧
        carry (columnSum b W) W = 0 ∧ W = V := by
  exact actual_nongrowing_twelfth_from_eleventh s J v p r z u a U V hs hE

#print axioms twelfth_front_nongrowing
#print axioms actual_nongrowing_twelfth_from_eleventh
