import P196.UniformCapLeftTailDynamics.TripleCountermodel
import P196.UniformCapLeftTailDynamics.Phase227_0AllWidths

/-! Bind the independently checked projected trace to its physical
nonrealization theorem. This excludes this trace, not every triple loop. -/
namespace UniformCapLeftTailTriples
open N76UniformCapGluing N76UniformCapAccounting UniformCapLeftTailDynamics

set_option Elab.async false
set_option maxHeartbeats 1000000

def RealizesTriples (Q : Nat → List Nat) : Prop :=
  ∀ t, t<228 → ∃ P : List Nat,
    Q t=P++[(row t).w,(row t).z,(row t).x]

/-- The explicit closed projected trace cannot be the last three
coefficients of any finite physical returning left-cap family. -/
theorem checked_trace_has_no_physical_realization
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hq : RealizesTriples Q) : False := by
  obtain ⟨P227,h227⟩ := hq 227 (by decide)
  obtain ⟨P0,h0⟩ := hq 0 (by decide)
  obtain ⟨P1,h1⟩ := hq 1 (by decide)
  change Q 227=P227++[10,12,12] at h227
  change Q 0=P0++[6,6,2] at h0
  change Q 1=P1++[6,12,8] at h1
  exact returning_left_triple_trace_rejected Q h P227 P0 P1 h227 h0 h1

#print axioms checked_trace_has_no_physical_realization
end UniformCapLeftTailTriples
