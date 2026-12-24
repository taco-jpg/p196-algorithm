import P196.Boundaries.Seam76.FlexibleCapChain.PhaseSixFlexible
import P196.Boundaries.Seam76.FlexibleCapChain.PhaseEight

/-! The separately proved full-word interfaces compose into three actual
consecutive original edges. No independently selected successor is inserted. -/
namespace N228GuardedCaps.FlexibleBridge

open MovingWall N76CycleLift N76FlexibleCaps

set_option Elab.async false

theorem three_original_edges (M : List Nat) (hM : ∀ v ∈ M, v ≤ 18) :
    ∃ K : List Nat, K.length = M.length + 1 ∧ (∀ v ∈ K, v ≤ 18) ∧
      mwedgeOK 10 (localEdge 6 (cappedWord 7 1 4 M) (incoming 16 K)) = true ∧
      mwedgeOK 10 (localEdge 7 (incoming 16 K) (outgoing 16 K)) = true ∧
      mwedgeOK 10 (localEdge 8 (outgoing 16 K)
        (tailTenOut (outgoingCore 16 K))) = true := by
  obtain ⟨K,hK,hKb,hsucc⟩ := alternative_phase6_successor M hM
  have he := alternative_phase6_accepted M hM
  rw [hsucc] at he
  exact ⟨K,hK,hKb,he,phase7_accepted 16 K (by decide) (by decide) hKb,
    phase8_after_phase7 16 K hKb⟩

/-- Every bounded length14 middle produces a chain of four width18 seam
words with all three original transitions accepted. Closure is not asserted. -/
theorem three_original_edges_width18 (M : List Nat)
    (hM : ∀ v ∈ M, v ≤ 18) (hlen : M.length = 14) :
    ∃ K : List Nat, K.length = 15 ∧ (∀ v ∈ K, v ≤ 18) ∧
      (cappedWord 7 1 4 M).length = 18 ∧ (incoming 16 K).length = 18 ∧
      (outgoing 16 K).length = 18 ∧ (tailTenOut (outgoingCore 16 K)).length = 18 ∧
      mwedgeOK 10 (localEdge 6 (cappedWord 7 1 4 M) (incoming 16 K)) = true ∧
      mwedgeOK 10 (localEdge 7 (incoming 16 K) (outgoing 16 K)) = true ∧
      mwedgeOK 10 (localEdge 8 (outgoing 16 K)
        (tailTenOut (outgoingCore 16 K))) = true := by
  obtain ⟨K,hK,hKb,h6,h7,h8⟩ := three_original_edges M hM
  have hk : K.length = 15 := by omega
  obtain ⟨h1,h2⟩ := phase7_width18 16 K hk
  have htail := congrArg List.length (phase7_outgoing_tail 16 K)
  simp only [List.length_append,List.length_cons,List.length_nil] at htail
  have h3 : (tailTenOut (outgoingCore 16 K)).length = 18 := by
    rw [tailTenOut_length]
    omega
  have h0 : (cappedWord 7 1 4 M).length = 18 := by rw [cappedWord_length,hlen]
  exact ⟨K,hk,hKb,h0,h1,h2,h3,h6,h7,h8⟩

#print axioms three_original_edges
#print axioms three_original_edges_width18
end N228GuardedCaps.FlexibleBridge
