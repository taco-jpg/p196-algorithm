import P196.UniformSixRelaxationProbe.FiniteSavedCoreIndexAlignment

/-! SOURCE ONLY, native review pending. Same observed four-coordinate return
at a multiple of six gives a closed observable saved-core index.
This is NOT a closed SeedId history, hidden-state return, monitor reset,
a First228 witness, or an original196 attachment.
No existing proof, search, or object intake is rerun. -/
namespace UniformSixRelaxationProbe.First228VisibleCoreIndexReturn

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge N76UniformCapGluing
open SpatialFourRigidity.PeriodFree
open StationaryTripleCycle StationaryTripleProjection StationaryGraphCertificate
open StationaryTripleRankData StationaryClockComplement
open FiniteNormalizedComputedEdges

set_option autoImplicit false
set_option Elab.async false

/-- The normalized clock returns after any multiple of six. -/
theorem normalized_phase_return
    (rotation start N : Nat) (hperiod : 6 ∣ N) :
    normalizedPhase rotation (start+N) = normalizedPhase rotation start := by
  apply Fin.ext
  change ((start+N+clockOffset rotation)%6) =
    ((start+clockOffset rotation)%6)
  obtain ⟨k,hk⟩ := hperiod
  rw [hk]
  omega

/-- The actual three coefficients and inlet at the same absolute column
give equality of the entire normalized observable code. -/
theorem observed_code_return
    (E : Nat → MWEdge) (rotation start N K : Nat)
    (hperiod : 6 ∣ N)
    (hw : Fields.column E (start+N) K = Fields.column E start K)
    (hz : Fields.column E (start+N) (K+1) = Fields.column E start (K+1))
    (hx : Fields.column E (start+N) (K+2) = Fields.column E start (K+2))
    (hb : Fields.inlet E (start+N) K = Fields.inlet E start K) :
    observedCode E rotation (start+N) K = observedCode E rotation start K := by
  have hv : observedVertex E (start+N) K = observedVertex E start K := by
    simp only [observedVertex, hw, hz, hx, hb]
  unfold observedCode
  rw [normalized_phase_return rotation start N hperiod, hv]

/-- Close only the supplied observable index sequence, using exactly
its two endpoint code bindings. No independent index selection occurs. -/
theorem supplied_core_index_return
    (E : Nat → MWEdge) (rotation start N K : Nat)
    (hperiod : 6 ∣ N)
    (hw : Fields.column E (start+N) K = Fields.column E start K)
    (hz : Fields.column E (start+N) (K+1) = Fields.column E start (K+1))
    (hx : Fields.column E (start+N) (K+2) = Fields.column E start (K+2))
    (hb : Fields.inlet E (start+N) K = Fields.inlet E start K)
    (index : Fin (N+1) → Fin coreCount)
    (hindex : ∀ j : Fin (N+1),
      coreId (index j) = observedCode E rotation (start+j.val) K) :
    index ⟨N,by omega⟩ = index ⟨0,by omega⟩ := by
  apply FiniteSavedCoreIndexAlignment.coreId_injective
  calc
    coreId (index ⟨N,by omega⟩) =
        observedCode E rotation (start+N) K :=
      hindex ⟨N,by omega⟩
    _ = observedCode E rotation start K :=
      observed_code_return E rotation start N K hperiod hw hz hx hb
    _ = coreId (index ⟨0,by omega⟩) := by
      simpa only [Nat.add_zero] using (hindex ⟨0,by omega⟩).symm

#print axioms normalized_phase_return
#print axioms observed_code_return
#print axioms supplied_core_index_return

end UniformSixRelaxationProbe.First228VisibleCoreIndexReturn
