import P196.UniformSixRelaxationProbe.PhysicalThreeTailStep
import P196.UniformSixRelaxationProbe.StationaryClockComplement
import P196.UniformSixRelaxationProbe.FinitePhysicalGraph

/-!
Actual normalized observed edges in the complete computed graph.
The source fourth coefficient and inlet are the same physical fields.
Target compressed validity is explicit. Its proof may come from a saved
core certificate, even when the target is the terminal physical row.
An auxiliary Row lifts only that observed target vertex; no claim about
the target's hidden coordinates, a hidden path, or a hidden period follows.
The separate saved-159 adjacency comparison is not assumed here.
-/
namespace UniformSixRelaxationProbe.FiniteNormalizedComputedEdges

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge N76UniformCapGluing
open SpatialFourRigidity.PeriodFree
open UniformCapLeftTailTriples (ThreeTailStep)
open StationaryTripleCycle StationaryTripleProjection StationaryGraphCertificate
open StationaryTripleTailBridge StationaryClockComplement
open FinitePhysicalTripleProjection (actualRow)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The fourth observed coordinate is the actual inlet at K, including
at a terminal row. It is not defined using a terminal hidden quotient. -/
def observedVertex (E : Nat → MWEdge) (t K : Nat) : Vertex :=
  ⟨Fields.column E t K,Fields.column E t (K+1),
    Fields.column E t (K+2),Fields.inlet E t K⟩

def observedCode (E : Nat → MWEdge) (rotation t K : Nat) : Nat :=
  encode (normalizedPhase rotation t)
    (normalizeVertex rotation (observedVertex E t K))

private theorem normalized_phase_next (rotation t : Nat) :
    normalizedPhase rotation (t+1)=next (normalizedPhase rotation t) := by
  have hi : (t+1)+clockOffset rotation=(t+clockOffset rotation)+1 := by omega
  change phase ((t+1)+clockOffset rotation)=next (phase (t+clockOffset rotation))
  rw [hi]
  exact reference_phase_successor (t+clockOffset rotation)

private theorem normalized_source_valid (rotation t : Nat) (s r : Row)
    (h : ThreeTailStep (decide (t%2=0)) false (sixValue rotation t)
      s.v s.w s.z s.x s.inlet r.w r.z r.x) :
    ValidNode (normalizedPhase rotation t)
      (normalizeVertex rotation (project s)) := by
  have hn := normalized_three_tail rotation t s r h
  have hv := (reference_valid_and_updates_of_three_tail_step
    (t+clockOffset rotation) (normalizeRow rotation s)
      (normalizeRow rotation r) hn).1
  have hp := valid_project (normalizedPhase rotation t) (normalizeRow rotation s) hv
  rw [normalized_project rotation s h.1 h.2.1] at hp
  exact hp

/-- A normalized three-tail update determines the compressed edge once
the exact observed target is valid. Its auxiliary lift is not identified
with any actual hidden target coefficient or inlet. -/
theorem normalized_three_tail_edge (rotation t : Nat) (s r : Row) (q : Vertex)
    (h : ThreeTailStep (decide (t%2=0)) false (sixValue rotation t)
      s.v s.w s.z s.x s.inlet r.w r.z r.x)
    (hq : ValidNode (normalizedPhase rotation (t+1)) q)
    (hw : q.w=(normalizeRow rotation r).w)
    (hz : q.z=(normalizeRow rotation r).z)
    (hx : q.x=(normalizeRow rotation r).x) :
    Edge (normalizedPhase rotation t)
      (normalizeVertex rotation (project s)) q := by
  obtain ⟨a,ha,hvalid⟩ := node_lift (normalizedPhase rotation (t+1)) q hq
  have haw : a.w=(normalizeRow rotation r).w := (congrArg Vertex.w ha).trans hw
  have haz : a.z=(normalizeRow rotation r).z := (congrArg Vertex.z ha).trans hz
  have hax : a.x=(normalizeRow rotation r).x := (congrArg Vertex.x ha).trans hx
  have hn := normalized_three_tail rotation t s r h
  have hs : Step (normalizedPhase rotation t) (normalizeRow rotation s) a := by
    apply reference_step_of_three_tail_step
      (t+clockOffset rotation) (normalizeRow rotation s) a
    · simpa only [haw,haz,hax] using hn
    · have hi : (t+clockOffset rotation)+1=(t+1)+clockOffset rotation := by omega
      simpa only [normalizedPhase,hi] using hvalid
  have he := step_project (normalizedPhase rotation t) (normalizeRow rotation s) a hs
  rw [normalized_project rotation s h.1 h.2.1,ha] at he
  exact he

private theorem observedVertex_eq_project {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t K : Nat)
    (ht : t<T) (hK : K+5<M) (ho : origin t+1≤K) :
    observedVertex E t K=project (actualRow E t K) := by
  have hindex : K-1+1=K := by omega
  have hlow : Fields.inlet E t K =
      (Fields.column E t (K-1)+Fields.inlet E t (K-1))/10 := by
    simpa only [hindex] using
      Physical.inlet_step E h t (K-1) ht (by omega) (by omega)
  change (⟨Fields.column E t K,Fields.column E t (K+1),
      Fields.column E t (K+2),Fields.inlet E t K⟩ : Vertex) =
    ⟨Fields.column E t K,Fields.column E t (K+1),
      Fields.column E t (K+2),
      (Fields.column E t (K-1)+Fields.inlet E t (K-1))/10⟩
  rw [hlow]

private theorem normalized_observed_coordinates
    (E : Nat → MWEdge) (rotation t K : Nat) :
    (normalizeVertex rotation (observedVertex E t K)).w=
        (normalizeRow rotation (actualRow E t K)).w ∧
    (normalizeVertex rotation (observedVertex E t K)).z=
        (normalizeRow rotation (actualRow E t K)).z ∧
    (normalizeVertex rotation (observedVertex E t K)).x=
        (normalizeRow rotation (actualRow E t K)).x := by
  by_cases he : rotation%2=0 <;>
    simp [normalizeVertex,normalizeRow,he,complementVertex,complementRow,
      observedVertex,actualRow]

private theorem actual_three_tail {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T)
    (rotation t K : Nat) (ht : t<T) (hK : K+5<M)
    (ho : origin t+1≤K) (hn : origin (t+1)≤K)
    (hu0 : Fields.column E t (K+3)=sixValue rotation t)
    (hu1 : Fields.column E t (K+4)=sixValue rotation t)
    (huN : Fields.column E (t+1) (K+3)=sixValue rotation (t+1)) :
    ThreeTailStep (decide (t%2=0)) false (sixValue rotation t)
      (actualRow E t K).v (actualRow E t K).w
      (actualRow E t K).z (actualRow E t K).x (actualRow E t K).inlet
      (actualRow E (t+1) K).w (actualRow E (t+1) K).z
      (actualRow E (t+1) K).x := by
  simpa only [actualRow] using PhysicalThreeTailStep.fields_three_tail_step
    E h rotation t K ht hK ho hn hu0 hu1 huN

/-- Source validity is derived from the actual source fields and update.
No target source law or target hidden-port bound is used. -/
theorem fields_normalized_source_valid {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T)
    (rotation t K : Nat) (ht : t<T) (hK : K+5<M)
    (ho : origin t+1≤K) (hn : origin (t+1)≤K)
    (hu0 : Fields.column E t (K+3)=sixValue rotation t)
    (hu1 : Fields.column E t (K+4)=sixValue rotation t)
    (huN : Fields.column E (t+1) (K+3)=sixValue rotation (t+1)) :
    ValidNode (normalizedPhase rotation t)
      (normalizeVertex rotation (observedVertex E t K)) := by
  have htail := actual_three_tail E h rotation t K ht hK ho hn hu0 hu1 huN
  have hv := normalized_source_valid rotation t
    (actualRow E t K) (actualRow E (t+1) K) htail
  rw [← observedVertex_eq_project E h t K ht hK ho] at hv
  exact hv

/-- The actual normalized source and observed target satisfy the complete
compressed edge relation. The only target-side admissibility premise is
compressed ValidNode; no actual hidden target Row is asserted. -/
theorem fields_normalized_edge {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T)
    (rotation t K : Nat) (ht : t<T) (hK : K+5<M)
    (ho : origin t+1≤K) (hn : origin (t+1)≤K)
    (hu0 : Fields.column E t (K+3)=sixValue rotation t)
    (hu1 : Fields.column E t (K+4)=sixValue rotation t)
    (huN : Fields.column E (t+1) (K+3)=sixValue rotation (t+1))
    (htarget : ValidNode (normalizedPhase rotation (t+1))
      (normalizeVertex rotation (observedVertex E (t+1) K))) :
    Edge (normalizedPhase rotation t)
      (normalizeVertex rotation (observedVertex E t K))
      (normalizeVertex rotation (observedVertex E (t+1) K)) := by
  have htail := actual_three_tail E h rotation t K ht hK ho hn hu0 hu1 huN
  have hc := normalized_observed_coordinates E rotation (t+1) K
  have he := normalized_three_tail_edge rotation t
    (actualRow E t K) (actualRow E (t+1) K)
    (normalizeVertex rotation (observedVertex E (t+1) K))
    htail htarget hc.1 hc.2.1 hc.2.2
  rw [← observedVertex_eq_project E h t K ht hK ho] at he
  exact he

/-- Exact complete-row adjacency for the two actual observed codes.
This is the logical input to a separate equality certificate for the
saved 159-node/421-arrow table; it asserts no retained history or Entry. -/
theorem fields_normalized_computed_edge {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T)
    (rotation t K : Nat) (ht : t<T) (hK : K+5<M)
    (ho : origin t+1≤K) (hn : origin (t+1)≤K)
    (hu0 : Fields.column E t (K+3)=sixValue rotation t)
    (hu1 : Fields.column E t (K+4)=sixValue rotation t)
    (huN : Fields.column E (t+1) (K+3)=sixValue rotation (t+1))
    (htarget : ValidNode (normalizedPhase rotation (t+1))
      (normalizeVertex rotation (observedVertex E (t+1) K))) :
    computedRow (observedCode E rotation t K)=
        some (successors (normalizedPhase rotation t)
          (normalizeVertex rotation (observedVertex E t K))) ∧
    observedCode E rotation (t+1) K ∈
      successors (normalizedPhase rotation t)
        (normalizeVertex rotation (observedVertex E t K)) := by
  have he := fields_normalized_edge E h rotation t K ht hK ho hn hu0 hu1 huN htarget
  have hh := edge_computedRow (normalizedPhase rotation t)
    (normalizeVertex rotation (observedVertex E t K))
    (normalizeVertex rotation (observedVertex E (t+1) K)) he
  refine ⟨hh.1,?_⟩
  change encode (normalizedPhase rotation (t+1))
    (normalizeVertex rotation (observedVertex E (t+1) K)) ∈ _
  rw [normalized_phase_next rotation t]
  exact hh.2

#print axioms normalized_three_tail_edge
#print axioms fields_normalized_source_valid
#print axioms fields_normalized_edge
#print axioms fields_normalized_computed_edge

end UniformSixRelaxationProbe.FiniteNormalizedComputedEdges
