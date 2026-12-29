import CofinalNodeChecks3A
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedTransducer Agent107.FoldedDFA.Encoding
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem pred_cert_chunk120 : ∀ (a : Fin 40),
    let i : Fin 527 := ⟨a.val+120,by have := a.isLt; omega⟩
    predCheck i := by decide +kernel
#print axioms pred_cert_chunk120
theorem pred_cert_chunk160 : ∀ (a : Fin 40),
    let i : Fin 527 := ⟨a.val+160,by have := a.isLt; omega⟩
    predCheck i := by decide +kernel
#print axioms pred_cert_chunk160
theorem pred_cert_chunk200 : ∀ (a : Fin 40),
    let i : Fin 527 := ⟨a.val+200,by have := a.isLt; omega⟩
    predCheck i := by decide +kernel
#print axioms pred_cert_chunk200
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
