import CofinalRankData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedTransducer Agent107.FoldedDFA.Encoding
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem rank_cert_chunk140 : ∀ (a : Fin 10) (q : Fin 11),
    let i : Fin 223 := ⟨a.val+140,by have := a.isLt; omega⟩
    rankCheck (i,q) := by decide +kernel
#print axioms rank_cert_chunk140
theorem rank_cert_chunk150 : ∀ (a : Fin 10) (q : Fin 11),
    let i : Fin 223 := ⟨a.val+150,by have := a.isLt; omega⟩
    rankCheck (i,q) := by decide +kernel
#print axioms rank_cert_chunk150
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
