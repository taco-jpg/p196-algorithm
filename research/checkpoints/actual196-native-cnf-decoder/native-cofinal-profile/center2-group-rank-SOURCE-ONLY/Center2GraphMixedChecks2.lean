import Center2GraphMixedData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem center2GraphMixed_check_chunk96 : ∀ (a : Fin 24), let i : Fin Center2GraphMixedCount := ⟨a.val+96,by change a.val+96<920; have := a.isLt; omega⟩; center2GraphMixedReachCheck i ∧ center2GraphMixedPredCheck i := by decide +kernel
#print axioms center2GraphMixed_check_chunk96
theorem center2GraphMixed_check_chunk120 : ∀ (a : Fin 24), let i : Fin Center2GraphMixedCount := ⟨a.val+120,by change a.val+120<920; have := a.isLt; omega⟩; center2GraphMixedReachCheck i ∧ center2GraphMixedPredCheck i := by decide +kernel
#print axioms center2GraphMixed_check_chunk120
theorem center2GraphMixed_check_chunk144 : ∀ (a : Fin 24), let i : Fin Center2GraphMixedCount := ⟨a.val+144,by change a.val+144<920; have := a.isLt; omega⟩; center2GraphMixedReachCheck i ∧ center2GraphMixedPredCheck i := by decide +kernel
#print axioms center2GraphMixed_check_chunk144
theorem center2GraphMixed_check_chunk168 : ∀ (a : Fin 24), let i : Fin Center2GraphMixedCount := ⟨a.val+168,by change a.val+168<920; have := a.isLt; omega⟩; center2GraphMixedReachCheck i ∧ center2GraphMixedPredCheck i := by decide +kernel
#print axioms center2GraphMixed_check_chunk168
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
