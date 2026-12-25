import P196.UniformSixRelaxationProbe.PhysicalFourVisibleReturnCore
import P196.UniformSixRelaxationProbe.FiniteNormalizedComputedEdges
import P196.UniformSixRelaxationProbe.SavedCore159Adjacency

/-!
A finite physical window with four observed returns maps to the exact
saved159 adjacency. The accepted observed-core membership theorem is
reused. Source observations are bounded strictly before T; the terminal
observed tuple inherits its bounds from the first row by the four return
equalities. Its actual inlet is retained, even when start+N=T.

All code decoding uses an explicit Bounded vertex. The chosen dense
indices form one finite walk. No actual hidden target lift, hidden
period, retained-product Entry, successor closure, or global extension
is asserted. This source adds no graph enumeration or literal search.
-/
namespace UniformSixRelaxationProbe.FiniteNormalizedSavedCoreWindow

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge N76UniformCapGluing
open SpatialFourRigidity.PeriodFree
open StationaryTripleCycle StationaryTripleProjection StationaryGraphCertificate
open StationaryTripleRankData StationaryClockComplement
open FiniteNormalizedComputedEdges (observedVertex observedCode)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem observed_bounded {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t K : Nat)
    (ht : t<T) : Bounded (observedVertex E t K) :=
  ⟨Physical.column_bound E h t K ht,
   Physical.column_bound E h t (K+1) ht,
   Physical.column_bound E h t (K+2) ht,
   Physical.inlet_bound E h t K ht⟩

private theorem normalize_bounded (rotation : Nat) (q : Vertex)
    (hq : Bounded q) : Bounded (normalizeVertex rotation q) := by
  by_cases he : rotation%2=0
  · rw [normalizeVertex,if_pos he]
    exact hq
  · rw [normalizeVertex,if_neg he]
    exact ⟨Nat.sub_le 18 q.w,Nat.sub_le 18 q.z,
      Nat.sub_le 18 q.x,Nat.sub_le 1 q.b⟩

private theorem window_observed_bounded {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T)
    (rotation start N K : Nat) (hN : 0<N) (htime : start+N≤T)
    (hw : Fields.column E (start+N) K=Fields.column E start K)
    (hz : Fields.column E (start+N) (K+1)=Fields.column E start (K+1))
    (hx : Fields.column E (start+N) (K+2)=Fields.column E start (K+2))
    (hb : Fields.inlet E (start+N) K=Fields.inlet E start K) :
    ∀ j, j≤N →
      Bounded (normalizeVertex rotation (observedVertex E (start+j) K)) := by
  have hstart : start<T := by omega
  have hreturn : observedVertex E (start+N) K=observedVertex E start K := by
    unfold observedVertex
    rw [hw,hz,hx,hb]
  intro j hj
  apply normalize_bounded
  by_cases hlt : j<N
  · exact observed_bounded E h (start+j) K (by omega)
  · have he : j=N := by omega
    subst j
    rw [hreturn]
    exact observed_bounded E h start K hstart

private theorem valid_of_core_code (i : Fin coreCount) (p : StationaryTripleCycle.Phase)
    (q : Vertex) (hq : Bounded q) (hi : coreId i=encode p q) :
    ValidNode p q := by
  have hv := SavedCore159Adjacency.core_valid i
  simpa only [hi,phaseOf_encode p q hq,vertexOf_encode p q hq] using hv

/-- Actual normalized observations, including the closing row, are valid.
The terminal observed bounds come from its four returns to the first row. -/
theorem fields_four_visible_return_valid {M T : Nat}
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
        (normalizeVertex rotation (observedVertex E (start+j) K)) := by
  have hcore := PhysicalFourVisibleReturnCore.fields_four_visible_return_in_saved_core
    E h rotation start N K hN hperiod htime hK ho hterminalOrigin
    hu hterminalUniform hw hz hx hb
  have hbounded := window_observed_bounded E h rotation start N K
    hN htime hw hz hx hb
  intro j hj
  obtain ⟨i,hi⟩ := hcore j hj
  exact valid_of_core_code i (normalizedPhase rotation (start+j))
    (normalizeVertex rotation (observedVertex E (start+j) K)) (hbounded j hj) hi

/-- Any two saved indices bound to consecutive actual observed codes
satisfy the exact saved adjacency. Target validity is derived from the
physical window. The finite-walk endpoint below supplies all indices. -/
theorem fields_four_visible_return_saved_edges {M T : Nat}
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
      SavedCore159Adjacency.Adjacent i k := by
  have hvalid := fields_four_visible_return_valid
    E h rotation start N K hN hperiod htime hK ho hterminalOrigin
    hu hterminalUniform hw hz hx hb
  intro j hj i k hi hk
  have hnext : j+1≤N := by omega
  have hnextOrigin : origin (start+(j+1))≤K := by
    by_cases hlast : j+1=N
    · rw [hlast]
      exact hterminalOrigin
    · have hinside : j+1<N := by omega
      have hh := ho (j+1) hinside
      omega
  have hnextUniform :
      Fields.column E (start+(j+1)) (K+3)=sixValue rotation (start+(j+1)) := by
    by_cases hlast : j+1=N
    · rw [hlast]
      exact hterminalUniform
    · exact (hu (j+1) (by omega)).1
  have hn : origin ((start+j)+1)≤K := by
    exact hnextOrigin
  have hun :
      Fields.column E ((start+j)+1) (K+3)=sixValue rotation ((start+j)+1) := by
    exact hnextUniform
  have htarget :
      ValidNode (normalizedPhase rotation ((start+j)+1))
        (normalizeVertex rotation (observedVertex E ((start+j)+1) K)) := by
    exact hvalid (j+1) hnext
  have he := FiniteNormalizedComputedEdges.fields_normalized_computed_edge
    E h rotation (start+j) K (by omega) hK (ho j hj) hn
    (hu j hj).1 (hu j hj).2 hun htarget
  let out := successors (normalizedPhase rotation (start+j))
    (normalizeVertex rotation (observedVertex E (start+j) K))
  have hrow : computedRow (coreId i)=some out := by
    rw [hi]
    exact he.1
  have hmember : coreId k∈out := by
    rw [hk]
    exact he.2
  exact SavedCore159Adjacency.computed_edge_saved i k out hrow hmember

/-- One finite index sequence represents every observation and every
consecutive saved edge. The chosen indices carry no hidden physical state. -/
theorem fields_four_visible_return_saved_walk {M T : Nat}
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
          (index ⟨j.val+1,by have hj := j.isLt; omega⟩)) := by
  classical
  have hcore := PhysicalFourVisibleReturnCore.fields_four_visible_return_in_saved_core
    E h rotation start N K hN hperiod htime hK ho hterminalOrigin
    hu hterminalUniform hw hz hx hb
  have hm : ∀ j : Fin (N+1), ∃ i : Fin coreCount,
      coreId i=observedCode E rotation (start+j.val) K := by
    intro j
    exact hcore j.val (by have hj := j.isLt; omega)
  let index : Fin (N+1) → Fin coreCount := fun j => Classical.choose (hm j)
  have hindex : ∀ j : Fin (N+1),
      coreId (index j)=observedCode E rotation (start+j.val) K := by
    intro j
    exact Classical.choose_spec (hm j)
  have hedge := fields_four_visible_return_saved_edges
    E h rotation start N K hN hperiod htime hK ho hterminalOrigin
    hu hterminalUniform hw hz hx hb
  refine ⟨index,hindex,?_⟩
  intro j
  exact hedge j.val j.isLt
    (index ⟨j.val,by have hj := j.isLt; omega⟩)
    (index ⟨j.val+1,by have hj := j.isLt; omega⟩)
    (hindex ⟨j.val,by have hj := j.isLt; omega⟩)
    (hindex ⟨j.val+1,by have hj := j.isLt; omega⟩)

#print axioms fields_four_visible_return_valid
#print axioms fields_four_visible_return_saved_edges
#print axioms fields_four_visible_return_saved_walk

end UniformSixRelaxationProbe.FiniteNormalizedSavedCoreWindow
