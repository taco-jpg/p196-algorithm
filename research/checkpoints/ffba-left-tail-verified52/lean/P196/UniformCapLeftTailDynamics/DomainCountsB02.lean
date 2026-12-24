import P196.UniformCapLeftTailDynamics.DomainCountsCore

/-! Exact domain statistics for rotation 0, phases 76 through 113.
Literal totals are independently checked against unchanged admissibleLast. -/
namespace UniformCapLeftTailDomains
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open UniformCapLeftTailDynamics
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 24000000

theorem counts_0_2 :
    CountBatch 0 (phaseCountBatch 2) 90 7 26 := by
  unfold CountBatch phaseCountBatch
  decide +kernel

#print axioms counts_0_2
end UniformCapLeftTailDomains
