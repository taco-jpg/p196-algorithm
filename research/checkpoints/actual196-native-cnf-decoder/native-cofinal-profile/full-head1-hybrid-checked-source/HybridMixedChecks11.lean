import HybridMixedData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hybridMixed_check_chunk960 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+960,by change a.val+960<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk960
theorem hybridMixed_check_chunk984 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+984,by change a.val+984<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk984
theorem hybridMixed_check_chunk1008 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+1008,by change a.val+1008<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk1008
theorem hybridMixed_check_chunk1032 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+1032,by change a.val+1032<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk1032
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
