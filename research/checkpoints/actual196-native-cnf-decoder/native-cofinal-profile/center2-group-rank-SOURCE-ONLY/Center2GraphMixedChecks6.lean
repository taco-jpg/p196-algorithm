import Center2GraphMixedData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem center2GraphMixed_check_chunk480 : ∀ (a : Fin 24), let i : Fin Center2GraphMixedCount := ⟨a.val+480,by change a.val+480<920; have := a.isLt; omega⟩; center2GraphMixedReachCheck i ∧ center2GraphMixedPredCheck i := by decide +kernel
#print axioms center2GraphMixed_check_chunk480
theorem center2GraphMixed_check_chunk504 : ∀ (a : Fin 24), let i : Fin Center2GraphMixedCount := ⟨a.val+504,by change a.val+504<920; have := a.isLt; omega⟩; center2GraphMixedReachCheck i ∧ center2GraphMixedPredCheck i := by decide +kernel
#print axioms center2GraphMixed_check_chunk504
theorem center2GraphMixed_check_chunk528 : ∀ (a : Fin 24), let i : Fin Center2GraphMixedCount := ⟨a.val+528,by change a.val+528<920; have := a.isLt; omega⟩; center2GraphMixedReachCheck i ∧ center2GraphMixedPredCheck i := by decide +kernel
#print axioms center2GraphMixed_check_chunk528
theorem center2GraphMixed_check_chunk552 : ∀ (a : Fin 24), let i : Fin Center2GraphMixedCount := ⟨a.val+552,by change a.val+552<920; have := a.isLt; omega⟩; center2GraphMixedReachCheck i ∧ center2GraphMixedPredCheck i := by decide +kernel
#print axioms center2GraphMixed_check_chunk552
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
