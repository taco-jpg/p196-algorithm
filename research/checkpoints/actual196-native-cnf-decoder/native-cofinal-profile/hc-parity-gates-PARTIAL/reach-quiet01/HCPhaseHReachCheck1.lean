import HCPhaseHMetaAssembly
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
theorem hcPhaseH_reach_check1 : ∀ i : Fin 128, HCPhaseHRawReachOK ⟨i.val+0,by change i.val+0<411; have := i.isLt; omega⟩ := by decide +kernel
#print axioms hcPhaseH_reach_check1
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
