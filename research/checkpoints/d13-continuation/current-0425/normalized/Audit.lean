import P196.UniformSixRelaxationProbe.FiniteNormalizedComputedEdges

open UniformSixRelaxationProbe
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge N76UniformCapGluing
open SpatialFourRigidity.PeriodFree
open UniformCapLeftTailTriples (ThreeTailStep)
open StationaryTripleCycle StationaryTripleProjection StationaryGraphCertificate
open StationaryTripleTailBridge StationaryClockComplement
open FinitePhysicalTripleProjection (actualRow)
open UniformSixRelaxationProbe.FiniteNormalizedComputedEdges

set_option autoImplicit false
set_option Elab.async false

example (rotation t : Nat) (s r : Row) (q : Vertex)
    (h : ThreeTailStep (decide (t%2=0)) false (sixValue rotation t)
      s.v s.w s.z s.x s.inlet r.w r.z r.x)
    (hq : ValidNode (normalizedPhase rotation (t+1)) q)
    (hw : q.w=(normalizeRow rotation r).w)
    (hz : q.z=(normalizeRow rotation r).z)
    (hx : q.x=(normalizeRow rotation r).x) :
    Edge (normalizedPhase rotation t)
      (normalizeVertex rotation (project s)) q :=
  UniformSixRelaxationProbe.FiniteNormalizedComputedEdges.normalized_three_tail_edge rotation t s r q h hq hw hz hx

example {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T)
    (rotation t K : Nat) (ht : t<T) (hK : K+5<M)
    (ho : origin t+1≤K) (hn : origin (t+1)≤K)
    (hu0 : Fields.column E t (K+3)=sixValue rotation t)
    (hu1 : Fields.column E t (K+4)=sixValue rotation t)
    (huN : Fields.column E (t+1) (K+3)=sixValue rotation (t+1)) :
    ValidNode (normalizedPhase rotation t)
      (normalizeVertex rotation (observedVertex E t K)) :=
  UniformSixRelaxationProbe.FiniteNormalizedComputedEdges.fields_normalized_source_valid E h rotation t K ht hK ho hn hu0 hu1 huN

example {M T : Nat}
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
      (normalizeVertex rotation (observedVertex E (t+1) K)) :=
  UniformSixRelaxationProbe.FiniteNormalizedComputedEdges.fields_normalized_edge E h rotation t K ht hK ho hn hu0 hu1 huN htarget

example {M T : Nat}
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
        (normalizeVertex rotation (observedVertex E t K)) :=
  UniformSixRelaxationProbe.FiniteNormalizedComputedEdges.fields_normalized_computed_edge E h rotation t K ht hK ho hn hu0 hu1 huN htarget

#print axioms UniformSixRelaxationProbe.FiniteNormalizedComputedEdges.normalized_three_tail_edge
#print axioms UniformSixRelaxationProbe.FiniteNormalizedComputedEdges.fields_normalized_source_valid
#print axioms UniformSixRelaxationProbe.FiniteNormalizedComputedEdges.fields_normalized_edge
#print axioms UniformSixRelaxationProbe.FiniteNormalizedComputedEdges.fields_normalized_computed_edge
