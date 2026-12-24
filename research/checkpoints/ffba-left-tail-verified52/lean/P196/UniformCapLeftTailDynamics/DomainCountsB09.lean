import P196.UniformCapLeftTailDynamics.DomainCountsCore

/-! Exact domain statistics for rotation 1, phases 114 through 151.
Literal totals are independently checked against unchanged admissibleLast. -/
namespace UniformCapLeftTailDomains
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open UniformCapLeftTailDynamics
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 24000000

theorem counts_1_3 :
    CountBatch 1 (phaseCountBatch 3) 90 7 26 := by
  unfold CountBatch phaseCountBatch
  decide +kernel

#print axioms counts_1_3
end UniformCapLeftTailDomains
