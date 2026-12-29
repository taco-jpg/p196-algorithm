import HCPhaseCMetaAssembly
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
theorem hcPhaseC_reach_deep_bench : ∀ i : Fin 16,HCPhaseCRawReachOK ⟨i.val+313,by change i.val+313<329; have := i.isLt; omega⟩ := by decide +kernel
theorem hcPhaseC_dense_deep_bench : ∀ i : Fin 16,HCPhaseCRawDenseOK ⟨i.val+4268,by change i.val+4268<4284; have := i.isLt; omega⟩ := by decide +kernel
#print axioms hcPhaseC_reach_deep_bench
#print axioms hcPhaseC_dense_deep_bench
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
