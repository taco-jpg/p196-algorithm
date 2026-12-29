import HybridMixedData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hybridMixed_check_chunk672 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+672,by change a.val+672<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk672
theorem hybridMixed_check_chunk696 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+696,by change a.val+696<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk696
theorem hybridMixed_check_chunk720 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+720,by change a.val+720<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk720
theorem hybridMixed_check_chunk744 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+744,by change a.val+744<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk744
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
