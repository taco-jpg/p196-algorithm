import HybridMixedData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hybridMixed_check_chunk864 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+864,by change a.val+864<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk864
theorem hybridMixed_check_chunk888 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+888,by change a.val+888<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk888
theorem hybridMixed_check_chunk912 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+912,by change a.val+912<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk912
theorem hybridMixed_check_chunk936 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+936,by change a.val+936<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk936
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
