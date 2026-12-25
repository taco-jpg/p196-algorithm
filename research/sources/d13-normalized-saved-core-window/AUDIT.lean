import P196.UniformSixRelaxationProbe.FiniteNormalizedSavedCoreWindow

open UniformSixRelaxationProbe
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge N76UniformCapGluing
open SpatialFourRigidity.PeriodFree
open StationaryTripleCycle StationaryTripleProjection StationaryGraphCertificate
open StationaryTripleRankData StationaryClockComplement
open FiniteNormalizedComputedEdges (observedVertex observedCode)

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
    ∀ j, j≤N →
      ValidNode (normalizedPhase rotation (start+j))
        (normalizeVertex rotation (observedVertex E (start+j) K)) :=
  UniformSixRelaxationProbe.FiniteNormalizedSavedCoreWindow.fields_four_visible_return_valid E h rotation start N K hN hperiod htime hK ho hterminalOrigin
    hu hterminalUniform hw hz hx hb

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
    ∀ j, j<N → ∀ i k : Fin coreCount,
      coreId i=observedCode E rotation (start+j) K →
      coreId k=observedCode E rotation (start+(j+1)) K →
      SavedCore159Adjacency.Adjacent i k :=
  UniformSixRelaxationProbe.FiniteNormalizedSavedCoreWindow.fields_four_visible_return_saved_edges E h rotation start N K hN hperiod htime hK ho hterminalOrigin
    hu hterminalUniform hw hz hx hb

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
    ∃ index : Fin (N+1) → Fin coreCount,
      (∀ j : Fin (N+1),
        coreId (index j)=observedCode E rotation (start+j.val) K) ∧
      (∀ j : Fin N,
        SavedCore159Adjacency.Adjacent
          (index ⟨j.val,by have hj := j.isLt; omega⟩)
          (index ⟨j.val+1,by have hj := j.isLt; omega⟩)) :=
  UniformSixRelaxationProbe.FiniteNormalizedSavedCoreWindow.fields_four_visible_return_saved_walk E h rotation start N K hN hperiod htime hK ho hterminalOrigin
    hu hterminalUniform hw hz hx hb

#print axioms UniformSixRelaxationProbe.FiniteNormalizedSavedCoreWindow.fields_four_visible_return_valid
#print axioms UniformSixRelaxationProbe.FiniteNormalizedSavedCoreWindow.fields_four_visible_return_saved_edges
#print axioms UniformSixRelaxationProbe.FiniteNormalizedSavedCoreWindow.fields_four_visible_return_saved_walk
