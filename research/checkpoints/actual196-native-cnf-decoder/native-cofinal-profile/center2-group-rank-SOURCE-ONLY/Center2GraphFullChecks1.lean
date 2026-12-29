import Center2GraphFullData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem center2GraphFull_check_chunk0 : ∀ (a : Fin 7), let i : Fin Center2GraphFullCount := ⟨a.val+0,by change a.val+0<7; have := a.isLt; omega⟩; center2GraphFullReachCheck i ∧ center2GraphFullPredCheck i := by decide +kernel
#print axioms center2GraphFull_check_chunk0
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
