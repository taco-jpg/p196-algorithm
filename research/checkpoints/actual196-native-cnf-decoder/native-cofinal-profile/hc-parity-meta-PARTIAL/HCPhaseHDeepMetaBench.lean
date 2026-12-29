import HCPhaseHMetaAssembly
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
theorem hcPhaseH_reach_deep_bench : ∀ i : Fin 16,HCPhaseHRawReachOK ⟨i.val+395,by change i.val+395<411; have := i.isLt; omega⟩ := by decide +kernel
theorem hcPhaseH_dense_deep_bench : ∀ i : Fin 16,HCPhaseHRawDenseOK ⟨i.val+3589,by change i.val+3589<3605; have := i.isLt; omega⟩ := by decide +kernel
#print axioms hcPhaseH_reach_deep_bench
#print axioms hcPhaseH_dense_deep_bench
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
