import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.DomainBackwardB00

/-! Exact backward-domain batch: rotation 1, phases 0 through 37.
The decision proposition is preserved from the original DomainBackward module. -/
namespace UniformCapLeftTailDomains
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open UniformCapLeftTailDynamics
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 24000000

theorem backward_1_0 :
    (List.range 38).all (fun i => backwardCheck 1 (i+0))=true := by decide +kernel

#print axioms backward_1_0
end UniformCapLeftTailDomains
