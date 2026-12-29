import HybridFullData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hybridFull_check_chunk192 : ∀ (a : Fin 24), let i : Fin HybridFullCount := ⟨a.val+192,by change a.val+192<229; have := a.isLt; omega⟩; hybridFullReachCheck i ∧ hybridFullPredCheck i := by decide +kernel
#print axioms hybridFull_check_chunk192
theorem hybridFull_check_chunk216 : ∀ (a : Fin 13), let i : Fin HybridFullCount := ⟨a.val+216,by change a.val+216<229; have := a.isLt; omega⟩; hybridFullReachCheck i ∧ hybridFullPredCheck i := by decide +kernel
#print axioms hybridFull_check_chunk216
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
