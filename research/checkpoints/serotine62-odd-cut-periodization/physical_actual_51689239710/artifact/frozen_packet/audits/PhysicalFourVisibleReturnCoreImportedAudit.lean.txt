import P196.UniformSixRelaxationProbe.PhysicalFourVisibleReturnCore

/-! Full imported type and axiom audit for the sole terminal-inclusive endpoint.
Source only until checked against the exact future emitted object.
-/
namespace UniformSixRelaxationProbe.PhysicalFourVisibleReturnCoreImportedAudit

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge N76UniformCapGluing
open SpatialFourRigidity.PeriodFree
open StationaryTripleCycle StationaryTripleProjection StationaryGraphCertificate
open StationaryTripleRankData StationaryClockComplement

set_option autoImplicit false
set_option Elab.async false

example {M T : Nat}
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
           Fields.inlet E (start+j) K⟩) :=
  UniformSixRelaxationProbe.PhysicalFourVisibleReturnCore.fields_four_visible_return_in_saved_core
    E h rotation start N K hN hperiod htime hK ho hterminalOrigin
    hu hterminalUniform hw hz hx hb

#print axioms UniformSixRelaxationProbe.PhysicalFourVisibleReturnCore.fields_four_visible_return_in_saved_core

end UniformSixRelaxationProbe.PhysicalFourVisibleReturnCoreImportedAudit
