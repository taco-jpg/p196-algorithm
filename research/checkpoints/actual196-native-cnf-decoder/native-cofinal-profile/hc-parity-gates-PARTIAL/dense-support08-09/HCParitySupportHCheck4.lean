import HCParitySupportSelection
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
theorem hcParitysupporthCheck4 : ∀ (i:Fin 64) (r:Fin 2), HCParityHJointGate ⟨i.val+192,by change i.val+192<1873; have := i.isLt; omega⟩ r := by decide +kernel
#print axioms hcParitysupporthCheck4
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
