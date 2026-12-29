import CofinalRankData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedTransducer Agent107.FoldedDFA.Encoding
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem cover_cert_chunk0 : ∀ (a : Fin 20) (q : Fin 11),
    let i : Fin 223 := ⟨a.val+0,by have := a.isLt; omega⟩
    coverCheck i q := by decide +kernel
#print axioms cover_cert_chunk0
theorem cover_cert_chunk20 : ∀ (a : Fin 20) (q : Fin 11),
    let i : Fin 223 := ⟨a.val+20,by have := a.isLt; omega⟩
    coverCheck i q := by decide +kernel
#print axioms cover_cert_chunk20
theorem cover_cert_chunk40 : ∀ (a : Fin 20) (q : Fin 11),
    let i : Fin 223 := ⟨a.val+40,by have := a.isLt; omega⟩
    coverCheck i q := by decide +kernel
#print axioms cover_cert_chunk40
theorem cover_cert_chunk60 : ∀ (a : Fin 20) (q : Fin 11),
    let i : Fin 223 := ⟨a.val+60,by have := a.isLt; omega⟩
    coverCheck i q := by decide +kernel
#print axioms cover_cert_chunk60
theorem cover_cert_chunk80 : ∀ (a : Fin 20) (q : Fin 11),
    let i : Fin 223 := ⟨a.val+80,by have := a.isLt; omega⟩
    coverCheck i q := by decide +kernel
#print axioms cover_cert_chunk80
theorem cover_cert_chunk100 : ∀ (a : Fin 20) (q : Fin 11),
    let i : Fin 223 := ⟨a.val+100,by have := a.isLt; omega⟩
    coverCheck i q := by decide +kernel
#print axioms cover_cert_chunk100
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
