import HybridMixedData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hybridMixed_check_chunk0 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+0,by change a.val+0<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk0
theorem hybridMixed_check_chunk24 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+24,by change a.val+24<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk24
theorem hybridMixed_check_chunk48 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+48,by change a.val+48<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk48
theorem hybridMixed_check_chunk72 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+72,by change a.val+72<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk72
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
