import P196.TemporalCarry.Row

namespace P196.TemporalCarry

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalWidthGrowth NormalizationBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

example (n : Nat) (d : Nat → Nat) (L : Nat) (hc : Canonical n d L) :
    step (step n) + 99 * code (columnSum d L) L =
      factor (columnSum d L) L * step n :=
  two_step n d L hc
#print axioms two_step

example (n : Nat) (d q : Nat → Nat) (L : Nat)
    (hc : Canonical n d L) (hr : ∀ i, i < L → columnSum d L i = q i) :
    step (step n) + 99 * code q L = factor q L * step n :=
  two_step_of_representation n d q L hc hr
#print axioms two_step_of_representation

example (n : Nat) (d q : Nat → Nat) (L t : Nat)
    (hc : Canonical n d L) (hr : ∀ i, i < L → columnSum d L i = q i) :
    orbit n (t+2) + 99 * code (iterPairs q L t).2 (iterPairs q L t).1 =
      factor (iterPairs q L t).2 (iterPairs q L t).1 * orbit n (t+1) :=
  orbit_row n d q L t hc hr
#print axioms orbit_row

end P196.TemporalCarry
