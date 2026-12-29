import HybridFullData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hybridFull_check_chunk96 : ∀ (a : Fin 24), let i : Fin HybridFullCount := ⟨a.val+96,by change a.val+96<229; have := a.isLt; omega⟩; hybridFullReachCheck i ∧ hybridFullPredCheck i := by decide +kernel
#print axioms hybridFull_check_chunk96
theorem hybridFull_check_chunk120 : ∀ (a : Fin 24), let i : Fin HybridFullCount := ⟨a.val+120,by change a.val+120<229; have := a.isLt; omega⟩; hybridFullReachCheck i ∧ hybridFullPredCheck i := by decide +kernel
#print axioms hybridFull_check_chunk120
theorem hybridFull_check_chunk144 : ∀ (a : Fin 24), let i : Fin HybridFullCount := ⟨a.val+144,by change a.val+144<229; have := a.isLt; omega⟩; hybridFullReachCheck i ∧ hybridFullPredCheck i := by decide +kernel
#print axioms hybridFull_check_chunk144
theorem hybridFull_check_chunk168 : ∀ (a : Fin 24), let i : Fin HybridFullCount := ⟨a.val+168,by change a.val+168<229; have := a.isLt; omega⟩; hybridFullReachCheck i ∧ hybridFullPredCheck i := by decide +kernel
#print axioms hybridFull_check_chunk168
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
