import HCParitySupportSelection
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
theorem hcParitysupportcCheck35S2 : ∀ (i : Fin 16) (r : Fin 2), HCParitySupportCGate ⟨i.val+2192,by change i.val+2192<2331; have := i.isLt; omega⟩ r := by decide +kernel
#print axioms hcParitysupportcCheck35S2
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
