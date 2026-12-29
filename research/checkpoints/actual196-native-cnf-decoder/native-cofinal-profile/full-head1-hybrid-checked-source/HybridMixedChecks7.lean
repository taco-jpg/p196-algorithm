import HybridMixedData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hybridMixed_check_chunk576 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+576,by change a.val+576<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk576
theorem hybridMixed_check_chunk600 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+600,by change a.val+600<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk600
theorem hybridMixed_check_chunk624 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+624,by change a.val+624<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk624
theorem hybridMixed_check_chunk648 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+648,by change a.val+648<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk648
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
