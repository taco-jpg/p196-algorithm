import HCParityQuietFast
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
theorem hcParitySupportC_medium_bench: ∀ (i : Fin 16) (r : Fin 2), HCParitySupportCGate ⟨i.val+1892,by change i.val+1892<2331; have := i.isLt; omega⟩ r := by decide +kernel
#print axioms hcParitySupportC_medium_bench
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
