import HCParityQuietCompat
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
theorem hcParityReplacement_tiny_bench : ∀ i : Fin 4, HCParityReplacementGate ⟨i.val+149,by have := i.isLt; omega⟩ := by decide +kernel
#print axioms hcParityReplacement_tiny_bench
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
