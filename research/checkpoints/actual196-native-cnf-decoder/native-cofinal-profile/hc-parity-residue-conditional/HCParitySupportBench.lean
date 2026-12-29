import HCParityQuietCompat
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
theorem hcParitySupportH_deep_bench : ∀ (i : Fin 16) (r : Fin 2), HCParitySupportHGate ⟨i.val+1857,by change i.val+1857<1873; have := i.isLt; omega⟩ r := by decide +kernel
theorem hcParitySupportC_deep_bench : ∀ (i : Fin 16) (r : Fin 2), HCParitySupportCGate ⟨i.val+2315,by change i.val+2315<2331; have := i.isLt; omega⟩ r := by decide +kernel
theorem hcParityReplacement_deep_bench : ∀ i : Fin 16, HCParityReplacementGate ⟨i.val+137,by have := i.isLt; omega⟩ := by decide +kernel
theorem hcParityQuietH_bench : ∀ b∈hcQuietHPart10, QuietH b := by decide +kernel
#print axioms hcParitySupportH_deep_bench
#print axioms hcParitySupportC_deep_bench
#print axioms hcParityReplacement_deep_bench
#print axioms hcParityQuietH_bench
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
