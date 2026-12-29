import HybridMixedData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hybridMixed_check_chunk288 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+288,by change a.val+288<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk288
theorem hybridMixed_check_chunk312 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+312,by change a.val+312<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk312
theorem hybridMixed_check_chunk336 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+336,by change a.val+336<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk336
theorem hybridMixed_check_chunk360 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+360,by change a.val+360<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk360
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
