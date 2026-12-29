import HCParitySupportSelection
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
theorem hcParityRiskCheck3 : ∀ x∈hcRiskHPart3, HCParityHCompatGate x.1 x.2 := by decide +kernel
#print axioms hcParityRiskCheck3
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
