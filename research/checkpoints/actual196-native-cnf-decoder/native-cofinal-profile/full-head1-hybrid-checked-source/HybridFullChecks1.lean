import HybridFullData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hybridFull_check_chunk0 : ∀ (a : Fin 24), let i : Fin HybridFullCount := ⟨a.val+0,by change a.val+0<229; have := a.isLt; omega⟩; hybridFullReachCheck i ∧ hybridFullPredCheck i := by decide +kernel
#print axioms hybridFull_check_chunk0
theorem hybridFull_check_chunk24 : ∀ (a : Fin 24), let i : Fin HybridFullCount := ⟨a.val+24,by change a.val+24<229; have := a.isLt; omega⟩; hybridFullReachCheck i ∧ hybridFullPredCheck i := by decide +kernel
#print axioms hybridFull_check_chunk24
theorem hybridFull_check_chunk48 : ∀ (a : Fin 24), let i : Fin HybridFullCount := ⟨a.val+48,by change a.val+48<229; have := a.isLt; omega⟩; hybridFullReachCheck i ∧ hybridFullPredCheck i := by decide +kernel
#print axioms hybridFull_check_chunk48
theorem hybridFull_check_chunk72 : ∀ (a : Fin 24), let i : Fin HybridFullCount := ⟨a.val+72,by change a.val+72<229; have := a.isLt; omega⟩; hybridFullReachCheck i ∧ hybridFullPredCheck i := by decide +kernel
#print axioms hybridFull_check_chunk72
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
