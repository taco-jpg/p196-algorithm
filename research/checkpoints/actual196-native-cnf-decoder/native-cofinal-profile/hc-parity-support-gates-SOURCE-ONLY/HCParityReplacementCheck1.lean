import HCParitySupportSelection
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
theorem hcParityreplacementCheck1 : ∀ i:Fin 16, HCParityReplacementGate ⟨i.val+0,by have := i.isLt; omega⟩ := by decide +kernel
#print axioms hcParityreplacementCheck1
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
