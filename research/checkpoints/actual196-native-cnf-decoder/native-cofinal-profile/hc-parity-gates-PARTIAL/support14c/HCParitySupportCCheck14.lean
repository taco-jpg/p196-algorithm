import HCParitySupportSelection
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
theorem hcParitysupportcCheck14 : ∀ (i:Fin 64) (r:Fin 2), HCParitySupportCGate ⟨i.val+832,by change i.val+832<2331; have := i.isLt; omega⟩ r := by decide +kernel
#print axioms hcParitysupportcCheck14
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
