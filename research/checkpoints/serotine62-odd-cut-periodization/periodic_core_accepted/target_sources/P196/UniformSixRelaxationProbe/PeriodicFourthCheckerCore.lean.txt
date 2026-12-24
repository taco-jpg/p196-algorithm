import P196.UniformSixRelaxationProbe.PeriodicObservedCore
import P196.UniformSixRelaxationProbe.StationaryFourthFinite

/-!
Thin checker consumers of the horizon-twelve observed-core implication.

The accepted check_iff_coherent theorem supplies exactly the original finite
CoherentFourthUpTo contract. The explicit reference-clock equality then allows
the existing general-horizon consumer to apply. Saved-core membership is a
necessary condition for a passing checker under the supplied periodicity
hypotheses; no converse, full fourth periodization or physical realization
is asserted.

These two endpoints remain source-only. The PeriodicObservedCore dependency
is the unchanged horizon-twelve draft at source48f3a8cd.
-/
namespace UniformSixRelaxationProbe.PeriodicFourthCheckerCore

open N76UniformCapGluing
open StationaryFourthFinite
open StationaryTripleCycle StationaryTripleProjection
open StationaryGraphCertificate StationaryTripleRankData

set_option autoImplicit false
set_option Elab.async false

/-- A passing original finite fourth checker at any horizon T >= 12
places every supplied periodic observed vertex in the saved core. -/
theorem check_in_saved_core
    (d : Observed) (T : Nat)
    (hT : 12 ≤ T)
    (hu : d.u = sixValue 0)
    (hobs :
      (∀ s, d.w (s % 12) = d.w s) ∧
      (∀ s, d.z (s % 12) = d.z s) ∧
      (∀ s, d.x (s % 12) = d.x s) ∧
      (∀ s, d.b (s % 12) = d.b s))
    (hcheck : check d T = true) :
    ∀ t : Nat, ∃ j : Fin coreCount,
      coreId j = encode (phase t)
        (Vertex.mk (d.w t) (d.z t) (d.x t) (d.b t)) := by
  have hc := (check_iff_coherent d T).mp hcheck
  rw [hu] at hc
  exact PeriodicObservedCore.coherent_ge_twelve_in_saved_core
    T d.w d.z d.x d.b hobs hT hc

/-- One supplied observed time outside the saved core forces the original
finite checker to return false. The time may be arbitrary because the
observations, including the visible quotient b, are periodic. -/
theorem check_false_of_outside_core
    (d : Observed) (T : Nat)
    (hT : 12 ≤ T)
    (hu : d.u = sixValue 0)
    (hobs :
      (∀ s, d.w (s % 12) = d.w s) ∧
      (∀ s, d.z (s % 12) = d.z s) ∧
      (∀ s, d.x (s % 12) = d.x s) ∧
      (∀ s, d.b (s % 12) = d.b s))
    (t : Nat)
    (houtside : ∀ j : Fin coreCount,
      coreId j ≠ encode (phase t)
        (Vertex.mk (d.w t) (d.z t) (d.x t) (d.b t))) :
    check d T = false := by
  cases hcheck : check d T with
  | false => rfl
  | true =>
    obtain ⟨j, hj⟩ := check_in_saved_core d T hT hu hobs hcheck t
    exact False.elim (houtside j hj)

#print axioms check_in_saved_core
#print axioms check_false_of_outside_core

end UniformSixRelaxationProbe.PeriodicFourthCheckerCore
