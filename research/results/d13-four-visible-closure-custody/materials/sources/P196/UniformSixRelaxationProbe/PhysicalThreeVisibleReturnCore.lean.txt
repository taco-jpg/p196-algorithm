import P196.UniformSixRelaxationProbe.PhysicalThreeTailStep
import P196.UniformSixRelaxationProbe.StationaryClockVisibleCycleCoreAbsolute

/-! Source-only physical consumer of the three-visible-return theorem.
Both new imports remain pending native acceptance. The original finite
Fields.Laws stream is never reindexed. The closing target uses only its
three observed coefficients and the single prescribed right boundary.
No source validity, hidden-port return or extra edge is required at N. -/
namespace UniformSixRelaxationProbe.PhysicalThreeVisibleReturnCore

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge N76UniformCapGluing
open SpatialFourRigidity.PeriodFree
open UniformCapLeftTailTriples (ThreeTailStep)
open StationaryTripleCycle StationaryTripleProjection StationaryGraphCertificate
open StationaryTripleRankData StationaryClockComplement

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- A finite physical window with three visible returns has all original
interior observed vertices in the normalized saved core. The displayed
fourth observed coordinate is the actual physical inlet at K. -/
theorem fields_three_visible_return_in_saved_core {M T : Nat}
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
    (hx : Fields.column E (start+N) (K+2)=Fields.column E start (K+2)) :
    ∀ j, j<N → ∃ i : Fin coreCount,
      coreId i = encode (normalizedPhase rotation (start+j))
        (normalizeVertex rotation
          ⟨Fields.column E (start+j) K,
           Fields.column E (start+j) (K+1),
           Fields.column E (start+j) (K+2),
           Fields.inlet E (start+j) K⟩) := by
  let a : Nat → Row := fun j =>
    ⟨Fields.column E (start+j) K,
     Fields.column E (start+j) (K+1),
     Fields.column E (start+j) (K+2),
     Fields.column E (start+j) (K-1),
     Fields.inlet E (start+j) (K-1)⟩
  have hedges : ∀ j, j<N →
      ThreeTailStep (decide ((start+j)%2=0)) false
        (sixValue rotation (start+j))
        (a j).v (a j).w (a j).z (a j).x (a j).inlet
        (a (j+1)).w (a (j+1)).z (a (j+1)).x := by
    intro j hj
    have ht : start+j<T := by omega
    have hs := ho j hj
    have hn : origin (start+j+1)≤K := by
      by_cases he : j+1=N
      · have hi : start+j+1=start+N := by omega
        rw [hi]
        exact hterminalOrigin
      · have hb := ho (j+1) (by omega)
        have hb' : origin (start+(j+1))≤K := by omega
        simpa only [Nat.add_assoc] using hb'
    have hb := hu j hj
    have huN : Fields.column E (start+j+1) (K+3)=
        sixValue rotation (start+j+1) := by
      by_cases he : j+1=N
      · have hi : start+j+1=start+N := by omega
        rw [hi]
        exact hterminalUniform
      · simpa only [Nat.add_assoc] using (hu (j+1) (by omega)).1
    have he := PhysicalThreeTailStep.fields_three_tail_step
      E h rotation (start+j) K ht hK hs hn hb.1 hb.2 huN
    simpa only [a,Nat.add_assoc] using he
  have hcore :=
    StationaryClockVisibleCycleCoreAbsolute.three_visible_return_in_saved_core
      rotation start N hN hperiod a hedges
      (by simpa only [a,Nat.add_zero] using hw)
      (by simpa only [a,Nat.add_zero] using hz)
      (by simpa only [a,Nat.add_zero] using hx)
  intro j hj
  obtain ⟨i,hi⟩ := hcore j hj
  have ht : start+j<T := by omega
  have hs := ho j hj
  have hindex : K-1+1=K := by omega
  have hlow : Fields.inlet E (start+j) K =
      (Fields.column E (start+j) (K-1)+
        Fields.inlet E (start+j) (K-1))/10 := by
    simpa only [hindex] using
      Physical.inlet_step E h (start+j) (K-1) ht (by omega) (by omega)
  change coreId i = encode (normalizedPhase rotation (start+j))
    (normalizeVertex rotation
      ⟨Fields.column E (start+j) K,
       Fields.column E (start+j) (K+1),
       Fields.column E (start+j) (K+2),
       (Fields.column E (start+j) (K-1)+
         Fields.inlet E (start+j) (K-1))/10⟩) at hi
  rw [← hlow] at hi
  exact ⟨i,hi⟩

#print axioms fields_three_visible_return_in_saved_core
end UniformSixRelaxationProbe.PhysicalThreeVisibleReturnCore
