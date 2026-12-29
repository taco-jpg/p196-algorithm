import HybridMixedData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hybridMixed_check_chunk1152 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+1152,by change a.val+1152<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk1152
theorem hybridMixed_check_chunk1176 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+1176,by change a.val+1176<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk1176
theorem hybridMixed_check_chunk1200 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+1200,by change a.val+1200<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk1200
theorem hybridMixed_check_chunk1224 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+1224,by change a.val+1224<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk1224
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
