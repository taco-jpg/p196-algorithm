import HybridMixedData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hybridMixed_check_chunk768 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+768,by change a.val+768<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk768
theorem hybridMixed_check_chunk792 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+792,by change a.val+792<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk792
theorem hybridMixed_check_chunk816 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+816,by change a.val+816<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk816
theorem hybridMixed_check_chunk840 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+840,by change a.val+840<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk840
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
