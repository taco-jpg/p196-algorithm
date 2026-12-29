import HCPhaseCMetaAssembly
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
theorem hcPhaseC_dense_check30 : ∀ i : Fin 128, HCPhaseCRawDenseOK ⟨i.val+3712,by change i.val+3712<4284; have := i.isLt; omega⟩ := by decide +kernel
#print axioms hcPhaseC_dense_check30
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
