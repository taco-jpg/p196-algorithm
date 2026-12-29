import HybridMixedData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hybridMixed_check_chunk1056 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+1056,by change a.val+1056<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk1056
theorem hybridMixed_check_chunk1080 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+1080,by change a.val+1080<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk1080
theorem hybridMixed_check_chunk1104 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+1104,by change a.val+1104<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk1104
theorem hybridMixed_check_chunk1128 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+1128,by change a.val+1128<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk1128
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
