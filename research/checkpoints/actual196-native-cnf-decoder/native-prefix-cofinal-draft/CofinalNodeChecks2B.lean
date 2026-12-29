import CofinalNodeChecks2A
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedTransducer Agent107.FoldedDFA.Encoding
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem reach_cert_chunk400 : ∀ (a : Fin 40),
    let i : Fin 527 := ⟨a.val+400,by have := a.isLt; omega⟩
    reachCheck i := by decide +kernel
#print axioms reach_cert_chunk400
theorem reach_cert_chunk440 : ∀ (a : Fin 40),
    let i : Fin 527 := ⟨a.val+440,by have := a.isLt; omega⟩
    reachCheck i := by decide +kernel
#print axioms reach_cert_chunk440
theorem reach_cert_chunk480 : ∀ (a : Fin 40),
    let i : Fin 527 := ⟨a.val+480,by have := a.isLt; omega⟩
    reachCheck i := by decide +kernel
#print axioms reach_cert_chunk480
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
