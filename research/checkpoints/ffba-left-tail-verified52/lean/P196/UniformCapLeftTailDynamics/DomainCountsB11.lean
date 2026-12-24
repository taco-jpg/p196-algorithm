import P196.UniformCapLeftTailDynamics.DomainCountsCore

/-! Exact domain statistics for rotation 1, phases 190 through 227.
Literal totals are independently checked against unchanged admissibleLast. -/
namespace UniformCapLeftTailDomains
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open UniformCapLeftTailDynamics
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 24000000

theorem counts_1_5 :
    CountBatch 1 (phaseCountBatch 5) 98 5 26 := by
  unfold CountBatch phaseCountBatch
  decide +kernel

#print axioms counts_1_5
end UniformCapLeftTailDomains
