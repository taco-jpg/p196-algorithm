import HCParitySupportSelection
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
theorem hcParitysupporthCheck7 : ∀ (i:Fin 64) (r:Fin 2), HCParityHJointGate ⟨i.val+384,by change i.val+384<1873; have := i.isLt; omega⟩ r := by decide +kernel
#print axioms hcParitysupporthCheck7
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
