import P196.UniformSixRelaxationProbe.StationaryFourthTerminalBridge
import P196.UniformSixRelaxationProbe.StationaryTripleFiniteCore

/-! Conditional composition with the already accepted original-Step rank
consumer. The rank-check hypotheses are unchanged. Explicit terminal
validity retains the two/six margins; without that premise one extra
projected edge supplies validity of the final triple target, yielding
two/seven margins. The observed quotient is the supplied b stream. -/
namespace UniformSixRelaxationProbe.StationaryFourthTerminalCore

open StationaryTripleCycle StationaryTripleProjection StationaryGraphCertificate
open StationaryTripleRankData StationaryTripleRankChecks
open StationaryFourthStream StationaryFourthTerminalBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def observedVertex (w z x b : Nat → Nat) (t : Nat) : Vertex :=
  ⟨w t,z t,x t,b t⟩

/-- The encoded quotient is the original visible b, because the original
fourth-value/inlet pair is used on both sides of the projection. -/
theorem project_row_of_witness
    (T : Nat) (w z x b v k : Nat → Nat)
    (h : ReferenceFourthWitness T w z x b v k)
    (t : Nat) (ht : t≤T) :
    project (rowOf w z x v k t)=observedVertex w z x b t := by
  change Vertex.mk (w t) (z t) (x t) ((v t+k t)/10)=
    Vertex.mk (w t) (z t) (x t) (b t)
  rw [←(h.1 t ht).2.2]

/-- Conditional saved-ID membership at the original two/six margins,
with terminal validity of the same witness supplied explicitly. -/
theorem witness_core_id_with_terminal_valid
    (hchecked : ∀ u : Fin count, rowCheck u.val=true)
    (hleftRank : ∀ u : Fin count, removedOut u=false → rank u≤2)
    (hrightRank : ∀ u : Fin count, removedOut u=true → rank u≤6)
    (T : Nat) (w z x b v k : Nat → Nat)
    (h : ReferenceFourthWitness T w z x b v k)
    (hterminal : Valid (phase T) (rowOf w z x v k T))
    (t : Nat) (left : 2≤t) (right : t+6≤T) :
    ∃ j : Fin coreCount,
      coreId j=encode (phase t) (observedVertex w z x b t) := by
  have hids := StationaryTripleFiniteCore.finite_path_core_id
    hchecked hleftRank hrightRank T (rowOf w z x v k)
    (witness_steps_with_terminal_valid T w z x b v k h hterminal)
    t left right
  have hp := project_row_of_witness T w z x b v k h t (by omega)
  simpa only [hp] using hids

/-- No terminal-validity premise is needed at two/seven margins. This
does not assert that seven is an optimal outgoing margin. -/
theorem witness_core_id_before_terminal
    (hchecked : ∀ u : Fin count, rowCheck u.val=true)
    (hleftRank : ∀ u : Fin count, removedOut u=false → rank u≤2)
    (hrightRank : ∀ u : Fin count, removedOut u=true → rank u≤6)
    (T : Nat) (w z x b v k : Nat → Nat)
    (h : ReferenceFourthWitness T w z x b v k)
    (t : Nat) (left : 2≤t) (right : t+7≤T) :
    ∃ j : Fin coreCount,
      coreId j=encode (phase t) (observedVertex w z x b t) := by
  have hsteps := witness_steps_on_prefix T (t+6) w z x b v k h (by omega)
  have hids := StationaryTripleFiniteCore.finite_path_core_id
    hchecked hleftRank hrightRank (t+6) (rowOf w z x v k)
    hsteps t left (Nat.le_refl _)
  have hp := project_row_of_witness T w z x b v k h t (by omega)
  simpa only [hp] using hids

/-- One identical witness pair certifies every eligible interior index.
Its complete original bounds, quotient equalities and odd guards survive. -/
theorem projected_witnesses_in_saved_core
    (hchecked : ∀ u : Fin count, rowCheck u.val=true)
    (hleftRank : ∀ u : Fin count, removedOut u=false → rank u≤2)
    (hrightRank : ∀ u : Fin count, removedOut u=true → rank u≤6)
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
  exact witness_core_id_before_terminal
    hchecked hleftRank hrightRank T w z x b v k hvk t left right

#print axioms project_row_of_witness
#print axioms witness_core_id_with_terminal_valid
#print axioms witness_core_id_before_terminal
#print axioms projected_witnesses_in_saved_core
end UniformSixRelaxationProbe.StationaryFourthTerminalCore
