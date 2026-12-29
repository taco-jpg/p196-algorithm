import P196.UniformSixRelaxationProbe.StationaryTripleRankEdgesAll
import P196.UniformSixRelaxationProbe.StationaryTripleRankBoundsComplete
import P196.UniformSixRelaxationProbe.StationaryTripleFiniteCore

/-! Final concrete consumer. This source is pending its full dependency gate.
No explicit rank-check or bound premise remains in these statements. -/
namespace UniformSixRelaxationProbe.StationaryTripleCore
open StationaryTripleCycle StationaryTripleProjection StationaryGraphCertificate
open StationaryTripleRankData
set_option autoImplicit false
set_option Elab.async false

theorem finite_path_in_saved_core
    (T : Nat) (p : Nat → Phase)
    (hp : ∀ s, s < T → p (s+1) = next (p s))
    (a : Nat → Row)
    (hstep : ∀ s, s < T → Step (p s) (a s) (a (s+1)))
    (t : Nat) (left : 2 ≤ t) (right : t+6 ≤ T) :
    ∃ j : Fin coreCount, coreId j = encode (p t) (project (a t)) :=
  StationaryTripleFiniteCore.finite_phase_path_core_id
    StationaryTripleRankChecks.all_rows_checked
    StationaryTripleRankBounds.rank_le_two_of_removedOut_false
    StationaryTripleRankBounds.rank_le_six_of_removedOut_true
    T p hp a hstep t left right

/-- The same coherent one-sided infinite path enters the saved core by time2.
This assumes the original stationary Step at every time; it does not assert
an actual196 physical path or persistent moving-column realization. -/
theorem infinite_path_eventually_in_saved_core
    (p : Nat → Phase) (hp : ∀ s, p (s+1) = next (p s))
    (a : Nat → Row) (hstep : ∀ s, Step (p s) (a s) (a (s+1)))
    (t : Nat) (left : 2 ≤ t) :
    ∃ j : Fin coreCount, coreId j = encode (p t) (project (a t)) :=
  finite_path_in_saved_core (t+6) p (fun s _ => hp s) a
    (fun s _ => hstep s) t left (Nat.le_refl _)

#print axioms finite_path_in_saved_core
#print axioms infinite_path_eventually_in_saved_core
end UniformSixRelaxationProbe.StationaryTripleCore
