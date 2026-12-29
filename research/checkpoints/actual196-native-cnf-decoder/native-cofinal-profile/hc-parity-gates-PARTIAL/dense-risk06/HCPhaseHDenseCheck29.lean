import HCPhaseHMetaAssembly
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
theorem hcPhaseH_dense_check29 : ∀ i : Fin 21, HCPhaseHRawDenseOK ⟨i.val+3584,by change i.val+3584<3605; have := i.isLt; omega⟩ := by decide +kernel
#print axioms hcPhaseH_dense_check29
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
