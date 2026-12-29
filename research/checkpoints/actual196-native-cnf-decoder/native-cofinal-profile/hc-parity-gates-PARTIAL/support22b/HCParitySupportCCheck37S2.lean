import HCParitySupportSelection
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
theorem hcParitysupportcCheck37S2 : ∀ (i : Fin 11) (r : Fin 2), HCParitySupportCGate ⟨i.val+2320,by change i.val+2320<2331; have := i.isLt; omega⟩ r := by decide +kernel
#print axioms hcParitysupportcCheck37S2
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
