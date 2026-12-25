import P196.UniformSixRelaxationProbe.PhysicalThreeVisibleReturnCore

/-!
Terminal-inclusive observed-core membership from four observed returns.
The three-return physical consumer is reused unchanged for every j<N.
At j=N, its j=0 result is transported by the four return equalities and
the six-periodic normalized phase. No terminal source or terminal Step
is asserted. Source only; the imported physical consumer remains pending.
-/
namespace UniformSixRelaxationProbe.PhysicalFourVisibleReturnCore

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge N76UniformCapGluing
open SpatialFourRigidity.PeriodFree
open StationaryTripleCycle StationaryTripleProjection StationaryGraphCertificate
open StationaryTripleRankData StationaryClockComplement

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- All observed vertices through the closing row lie in the normalized
saved core. The fourth return concerns the actual observed inlet at K,
not the hidden source coefficient or its preceding inlet. -/
theorem fields_four_visible_return_in_saved_core {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T)
    (rotation start N K : Nat) (hN : 0<N) (hperiod : 6 ∣ N)
    (htime : start+N≤T) (hK : K+5<M)
    (ho : ∀ j, j<N → origin (start+j)+1≤K)
    (hterminalOrigin : origin (start+N)≤K)
    (hu : ∀ j, j<N →
      Fields.column E (start+j) (K+3)=sixValue rotation (start+j) ∧
      Fields.column E (start+j) (K+4)=sixValue rotation (start+j))
    (hterminalUniform :
      Fields.column E (start+N) (K+3)=sixValue rotation (start+N))
    (hw : Fields.column E (start+N) K=Fields.column E start K)
    (hz : Fields.column E (start+N) (K+1)=Fields.column E start (K+1))
    (hx : Fields.column E (start+N) (K+2)=Fields.column E start (K+2))
    (hb : Fields.inlet E (start+N) K=Fields.inlet E start K) :
    ∀ j, j≤N → ∃ i : Fin coreCount,
      coreId i = encode (normalizedPhase rotation (start+j))
        (normalizeVertex rotation
          ⟨Fields.column E (start+j) K,
           Fields.column E (start+j) (K+1),
           Fields.column E (start+j) (K+2),
           Fields.inlet E (start+j) K⟩) := by
  have hcore := PhysicalThreeVisibleReturnCore.fields_three_visible_return_in_saved_core
    E h rotation start N K hN hperiod htime hK ho hterminalOrigin
    hu hterminalUniform hw hz hx
  intro j hj
  by_cases hlt : j<N
  · exact hcore j hlt
  · have he : j=N := by omega
    subst j
    obtain ⟨i,hi⟩ := hcore 0 hN
    have hphase :
        normalizedPhase rotation (start+N) = normalizedPhase rotation start := by
      apply Fin.eq_of_val_eq
      change (start+N+clockOffset rotation)%6 = (start+clockOffset rotation)%6
      have hp := PeriodicSegment.phase_preserved
        (start+clockOffset rotation) N 6 N hperiod
      simpa only [Nat.mod_self,Nat.add_zero,Nat.zero_add,
        Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hp.symm
    refine ⟨i,?_⟩
    simpa only [Nat.add_zero,hphase,hw,hz,hx,hb] using hi

#print axioms fields_four_visible_return_in_saved_core

end UniformSixRelaxationProbe.PhysicalFourVisibleReturnCore
