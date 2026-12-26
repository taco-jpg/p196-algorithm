import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.DomainBackwardB00

/-! Exact backward-domain batch: rotation 1, phases 76 through 113.
The decision proposition is preserved from the original DomainBackward module. -/
namespace UniformCapLeftTailDomains
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open UniformCapLeftTailDynamics
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 24000000

theorem backward_1_2 :
    (List.range 38).all (fun i => backwardCheck 1 (i+76))=true := by decide +kernel

#print axioms backward_1_2
end UniformCapLeftTailDomains
