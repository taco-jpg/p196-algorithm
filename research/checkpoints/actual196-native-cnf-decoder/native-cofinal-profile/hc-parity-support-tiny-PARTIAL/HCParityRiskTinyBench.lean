import HCParityQuietCompat
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
theorem hcParityRisk_tiny_bench : ∀ x∈([(63,0),(63,1),(64,0),(64,1)] : List (Fin HCGraphHCount × Fin 2)), HCParityHCompatGate x.1 x.2 := by decide +kernel
#print axioms hcParityRisk_tiny_bench
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
