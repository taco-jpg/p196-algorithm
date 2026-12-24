import P196.UniformSixRelaxationProbe.StationaryFourthTerminalCore
import P196.UniformSixRelaxationProbe.StationaryTripleCore
import P196.UniformSixRelaxationProbe.StationaryFourthFinite

/-! Concrete finite-checker composition. This draft depends on the complete
concrete StationaryTripleCore gate; that dependency remains explicit in
the source inventory. A passing fourth checker provides the same witness
pair on a finite reference-clock trace. Original-Step core membership
follows at two/seven margins, or at two/six with terminal validity of the
chosen witness. No physical adapter, cyclic continuation or P196 verdict
is supplied here. -/
namespace UniformSixRelaxationProbe.StationaryFourthSavedCore

open StationaryTripleCycle StationaryTripleProjection StationaryGraphCertificate
open StationaryTripleRankData StationaryTripleTailBridge
open StationaryFourthStream StationaryFourthTerminalBridge StationaryFourthTerminalCore

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- Concrete two/six membership, with explicit validity of the terminal
Row built from the unchanged fourth-value and inlet streams. -/
theorem witness_in_saved_core_with_terminal_valid
    (T : Nat) (w z x b v k : Nat → Nat)
    (h : ReferenceFourthWitness T w z x b v k)
    (hterminal : Valid (phase T) (rowOf w z x v k T))
    (t : Nat) (left : 2≤t) (right : t+6≤T) :
    ∃ j : Fin coreCount,
      coreId j=encode (phase t) (observedVertex w z x b t) := by
  have hids := StationaryTripleCore.finite_path_in_saved_core T phase
    (fun s _ => reference_phase_successor s) (rowOf w z x v k)
    (witness_steps_with_terminal_valid T w z x b v k h hterminal)
    t left right
  have hp := project_row_of_witness T w z x b v k h t (by omega)
  simpa only [hp] using hids

private theorem witness_in_saved_core_before_terminal
    (T : Nat) (w z x b v k : Nat → Nat)
    (h : ReferenceFourthWitness T w z x b v k)
    (t : Nat) (left : 2≤t) (right : t+7≤T) :
    ∃ j : Fin coreCount,
      coreId j=encode (phase t) (observedVertex w z x b t) := by
  have hids := StationaryTripleCore.finite_path_in_saved_core (t+6) phase
    (fun s _ => reference_phase_successor s) (rowOf w z x v k)
    (witness_steps_on_prefix T (t+6) w z x b v k h (by omega))
    t left (Nat.le_refl _)
  have hp := project_row_of_witness T w z x b v k h t (by omega)
  simpa only [hp] using hids

/-- One unchanged witness pair supports all eligible saved-ID conclusions;
the original terminal port bounds, visible quotients and odd guards remain
part of the returned witness contract. No terminal Valid premise is added. -/
theorem projected_fourth_witnesses_in_saved_core
    (T : Nat) (w z x b : Nat → Nat)
    (h : ProjectedFourthUpTo T uniform w z x b) :
    ∃ v k : Nat → Nat,
      ReferenceFourthWitness T w z x b v k ∧
      ∀ t, 2≤t → t+7≤T →
        ∃ j : Fin coreCount,
          coreId j=encode (phase t) (observedVertex w z x b t) := by
  obtain ⟨v,k,hvk⟩ := (projected_iff_same_witnesses T w z x b).mp h
  refine ⟨v,k,hvk,?_⟩
  intro t left right
  exact witness_in_saved_core_before_terminal T w z x b v k hvk t left right

/-- The exact R4 finite checker feeds the original-Step consumer, with
reference-clock equality explicit and all original witness data retained. -/
theorem checked_fourth_witnesses_in_saved_core
    (d : StationaryFourthFinite.Observed) (T : Nat)
    (hu : ∀ s, s<T → d.u s=uniform s)
    (hcheck : StationaryFourthFinite.check d T=true) :
    ∃ v k : Nat → Nat,
      ReferenceFourthWitness T d.w d.z d.x d.b v k ∧
      ∀ t, 2≤t → t+7≤T →
        ∃ j : Fin coreCount,
          coreId j=encode (phase t) (observedVertex d.w d.z d.x d.b t) := by
  apply projected_fourth_witnesses_in_saved_core T d.w d.z d.x d.b
  obtain ⟨v,k,hbounds,hedges,hguards⟩ :=
    (StationaryFourthFinite.check_iff_projected d T).mp hcheck
  refine ⟨v,k,hbounds,?_,hguards⟩
  intro s hs
  simpa only [hu s hs] using hedges s hs

/-- Saved159 membership of the supplied observed coefficients and quotient
at the stated finite interior. Seven is a sufficient, not an optimal,
outgoing margin in this theorem. -/
theorem checked_fourth_in_saved_core
    (d : StationaryFourthFinite.Observed) (T : Nat)
    (hu : ∀ s, s<T → d.u s=uniform s)
    (hcheck : StationaryFourthFinite.check d T=true)
    (t : Nat) (left : 2≤t) (right : t+7≤T) :
    ∃ j : Fin coreCount,
      coreId j=encode (phase t) (observedVertex d.w d.z d.x d.b t) := by
  obtain ⟨_v,_k,_hvk,hids⟩ := checked_fourth_witnesses_in_saved_core d T hu hcheck
  exact hids t left right

#print axioms witness_in_saved_core_with_terminal_valid
#print axioms projected_fourth_witnesses_in_saved_core
#print axioms checked_fourth_witnesses_in_saved_core
#print axioms checked_fourth_in_saved_core
end UniformSixRelaxationProbe.StationaryFourthSavedCore
