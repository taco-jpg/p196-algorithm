import Center2GraphMixedData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem center2GraphMixed_check_chunk192 : ∀ (a : Fin 24), let i : Fin Center2GraphMixedCount := ⟨a.val+192,by change a.val+192<920; have := a.isLt; omega⟩; center2GraphMixedReachCheck i ∧ center2GraphMixedPredCheck i := by decide +kernel
#print axioms center2GraphMixed_check_chunk192
theorem center2GraphMixed_check_chunk216 : ∀ (a : Fin 24), let i : Fin Center2GraphMixedCount := ⟨a.val+216,by change a.val+216<920; have := a.isLt; omega⟩; center2GraphMixedReachCheck i ∧ center2GraphMixedPredCheck i := by decide +kernel
#print axioms center2GraphMixed_check_chunk216
theorem center2GraphMixed_check_chunk240 : ∀ (a : Fin 24), let i : Fin Center2GraphMixedCount := ⟨a.val+240,by change a.val+240<920; have := a.isLt; omega⟩; center2GraphMixedReachCheck i ∧ center2GraphMixedPredCheck i := by decide +kernel
#print axioms center2GraphMixed_check_chunk240
theorem center2GraphMixed_check_chunk264 : ∀ (a : Fin 24), let i : Fin Center2GraphMixedCount := ⟨a.val+264,by change a.val+264<920; have := a.isLt; omega⟩; center2GraphMixedReachCheck i ∧ center2GraphMixedPredCheck i := by decide +kernel
#print axioms center2GraphMixed_check_chunk264
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
