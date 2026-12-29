import HybridMixedData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hybridMixed_check_chunk480 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+480,by change a.val+480<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk480
theorem hybridMixed_check_chunk504 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+504,by change a.val+504<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk504
theorem hybridMixed_check_chunk528 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+528,by change a.val+528<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk528
theorem hybridMixed_check_chunk552 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+552,by change a.val+552<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk552
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
