import HybridMixedData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hybridMixed_check_chunk1248 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+1248,by change a.val+1248<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk1248
theorem hybridMixed_check_chunk1272 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+1272,by change a.val+1272<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk1272
theorem hybridMixed_check_chunk1296 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+1296,by change a.val+1296<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk1296
theorem hybridMixed_check_chunk1320 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+1320,by change a.val+1320<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk1320
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
