import Center2GraphMixedData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem center2GraphMixed_check_chunk384 : ∀ (a : Fin 24), let i : Fin Center2GraphMixedCount := ⟨a.val+384,by change a.val+384<920; have := a.isLt; omega⟩; center2GraphMixedReachCheck i ∧ center2GraphMixedPredCheck i := by decide +kernel
#print axioms center2GraphMixed_check_chunk384
theorem center2GraphMixed_check_chunk408 : ∀ (a : Fin 24), let i : Fin Center2GraphMixedCount := ⟨a.val+408,by change a.val+408<920; have := a.isLt; omega⟩; center2GraphMixedReachCheck i ∧ center2GraphMixedPredCheck i := by decide +kernel
#print axioms center2GraphMixed_check_chunk408
theorem center2GraphMixed_check_chunk432 : ∀ (a : Fin 24), let i : Fin Center2GraphMixedCount := ⟨a.val+432,by change a.val+432<920; have := a.isLt; omega⟩; center2GraphMixedReachCheck i ∧ center2GraphMixedPredCheck i := by decide +kernel
#print axioms center2GraphMixed_check_chunk432
theorem center2GraphMixed_check_chunk456 : ∀ (a : Fin 24), let i : Fin Center2GraphMixedCount := ⟨a.val+456,by change a.val+456<920; have := a.isLt; omega⟩; center2GraphMixedReachCheck i ∧ center2GraphMixedPredCheck i := by decide +kernel
#print axioms center2GraphMixed_check_chunk456
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
