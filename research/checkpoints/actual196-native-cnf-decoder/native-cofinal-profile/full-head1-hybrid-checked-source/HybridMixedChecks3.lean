import HybridMixedData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hybridMixed_check_chunk192 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+192,by change a.val+192<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk192
theorem hybridMixed_check_chunk216 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+216,by change a.val+216<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk216
theorem hybridMixed_check_chunk240 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+240,by change a.val+240<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk240
theorem hybridMixed_check_chunk264 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+264,by change a.val+264<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk264
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
