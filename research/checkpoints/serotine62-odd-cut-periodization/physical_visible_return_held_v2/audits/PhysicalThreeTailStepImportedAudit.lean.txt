import P196.UniformSixRelaxationProbe.PhysicalThreeTailStep

/-! Full imported type and axiom audit for the sole one-edge physical endpoint.
Source only until checked against the exact emitted object.
-/
namespace UniformSixRelaxationProbe.PhysicalThreeTailStepImportedAudit

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge N76UniformCapGluing
open SpatialFourRigidity.PeriodFree
open UniformCapLeftTailTriples (ThreeTailStep)

set_option autoImplicit false
set_option Elab.async false

example {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (rotation t K : Nat)
    (ht : t<T) (hK : K+5<M)
    (ho : origin t+1≤K) (hn : origin (t+1)≤K)
    (hu0 : Fields.column E t (K+3)=sixValue rotation t)
    (hu1 : Fields.column E t (K+4)=sixValue rotation t)
    (huN : Fields.column E (t+1) (K+3)=sixValue rotation (t+1)) :
    ThreeTailStep (decide (t%2=0)) false (sixValue rotation t)
      (Fields.column E t (K-1))
      (Fields.column E t K) (Fields.column E t (K+1))
      (Fields.column E t (K+2)) (Fields.inlet E t (K-1))
      (Fields.column E (t+1) K)
      (Fields.column E (t+1) (K+1)) (Fields.column E (t+1) (K+2)) :=
  UniformSixRelaxationProbe.PhysicalThreeTailStep.fields_three_tail_step
    E h rotation t K ht hK ho hn hu0 hu1 huN

#print axioms UniformSixRelaxationProbe.PhysicalThreeTailStep.fields_three_tail_step

end UniformSixRelaxationProbe.PhysicalThreeTailStepImportedAudit
