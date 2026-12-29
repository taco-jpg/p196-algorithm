import HybridMixedData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hybridMixed_check_chunk384 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+384,by change a.val+384<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk384
theorem hybridMixed_check_chunk408 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+408,by change a.val+408<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk408
theorem hybridMixed_check_chunk432 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+432,by change a.val+432<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk432
theorem hybridMixed_check_chunk456 : ∀ (a : Fin 24), let i : Fin HybridMixedCount := ⟨a.val+456,by change a.val+456<1387; have := a.isLt; omega⟩; hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by decide +kernel
#print axioms hybridMixed_check_chunk456
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
