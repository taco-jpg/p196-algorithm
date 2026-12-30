import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.DomainPhases

/-! Exact backward-domain batch: rotation 0, phases 0 through 37.
The decision proposition is preserved from the original DomainBackward module. -/
namespace UniformCapLeftTailDomains
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open UniformCapLeftTailDynamics
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 24000000

def backwardCheck (r t : Nat) : Bool :=
  (List.range 19).all (fun x =>
    (phaseOutcomes r t x).all (fun y =>
      decide (y∈backwardDomain r (t+1) → x∈backwardDomain r t)))

theorem backward_0_0 :
    (List.range 38).all (fun i => backwardCheck 0 (i+0))=true := by decide +kernel

#print axioms backward_0_0
end UniformCapLeftTailDomains
