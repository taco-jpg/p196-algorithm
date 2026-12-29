import Center2GraphMixedData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem center2GraphMixed_check_chunk576 : ∀ (a : Fin 24), let i : Fin Center2GraphMixedCount := ⟨a.val+576,by change a.val+576<920; have := a.isLt; omega⟩; center2GraphMixedReachCheck i ∧ center2GraphMixedPredCheck i := by decide +kernel
#print axioms center2GraphMixed_check_chunk576
theorem center2GraphMixed_check_chunk600 : ∀ (a : Fin 24), let i : Fin Center2GraphMixedCount := ⟨a.val+600,by change a.val+600<920; have := a.isLt; omega⟩; center2GraphMixedReachCheck i ∧ center2GraphMixedPredCheck i := by decide +kernel
#print axioms center2GraphMixed_check_chunk600
theorem center2GraphMixed_check_chunk624 : ∀ (a : Fin 24), let i : Fin Center2GraphMixedCount := ⟨a.val+624,by change a.val+624<920; have := a.isLt; omega⟩; center2GraphMixedReachCheck i ∧ center2GraphMixedPredCheck i := by decide +kernel
#print axioms center2GraphMixed_check_chunk624
theorem center2GraphMixed_check_chunk648 : ∀ (a : Fin 24), let i : Fin Center2GraphMixedCount := ⟨a.val+648,by change a.val+648<920; have := a.isLt; omega⟩; center2GraphMixedReachCheck i ∧ center2GraphMixedPredCheck i := by decide +kernel
#print axioms center2GraphMixed_check_chunk648
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
