import Center2GraphMixedData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem center2GraphMixed_check_chunk864 : ∀ (a : Fin 24), let i : Fin Center2GraphMixedCount := ⟨a.val+864,by change a.val+864<920; have := a.isLt; omega⟩; center2GraphMixedReachCheck i ∧ center2GraphMixedPredCheck i := by decide +kernel
#print axioms center2GraphMixed_check_chunk864
theorem center2GraphMixed_check_chunk888 : ∀ (a : Fin 24), let i : Fin Center2GraphMixedCount := ⟨a.val+888,by change a.val+888<920; have := a.isLt; omega⟩; center2GraphMixedReachCheck i ∧ center2GraphMixedPredCheck i := by decide +kernel
#print axioms center2GraphMixed_check_chunk888
theorem center2GraphMixed_check_chunk912 : ∀ (a : Fin 8), let i : Fin Center2GraphMixedCount := ⟨a.val+912,by change a.val+912<920; have := a.isLt; omega⟩; center2GraphMixedReachCheck i ∧ center2GraphMixedPredCheck i := by decide +kernel
#print axioms center2GraphMixed_check_chunk912
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
