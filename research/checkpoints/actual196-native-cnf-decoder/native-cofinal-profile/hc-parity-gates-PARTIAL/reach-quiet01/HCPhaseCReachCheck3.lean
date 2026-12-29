import HCPhaseCMetaAssembly
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
theorem hcPhaseC_reach_check3 : ∀ i : Fin 73, HCPhaseCRawReachOK ⟨i.val+256,by change i.val+256<329; have := i.isLt; omega⟩ := by decide +kernel
#print axioms hcPhaseC_reach_check3
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
