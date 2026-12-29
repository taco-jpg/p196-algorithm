import CofinalRankData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedTransducer Agent107.FoldedDFA.Encoding
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem cover_cert_chunk120 : ∀ (a : Fin 20) (q : Fin 11),
    let i : Fin 223 := ⟨a.val+120,by have := a.isLt; omega⟩
    coverCheck i q := by decide +kernel
#print axioms cover_cert_chunk120
theorem cover_cert_chunk140 : ∀ (a : Fin 20) (q : Fin 11),
    let i : Fin 223 := ⟨a.val+140,by have := a.isLt; omega⟩
    coverCheck i q := by decide +kernel
#print axioms cover_cert_chunk140
theorem cover_cert_chunk160 : ∀ (a : Fin 20) (q : Fin 11),
    let i : Fin 223 := ⟨a.val+160,by have := a.isLt; omega⟩
    coverCheck i q := by decide +kernel
#print axioms cover_cert_chunk160
theorem cover_cert_chunk180 : ∀ (a : Fin 20) (q : Fin 11),
    let i : Fin 223 := ⟨a.val+180,by have := a.isLt; omega⟩
    coverCheck i q := by decide +kernel
#print axioms cover_cert_chunk180
theorem cover_cert_chunk200 : ∀ (a : Fin 20) (q : Fin 11),
    let i : Fin 223 := ⟨a.val+200,by have := a.isLt; omega⟩
    coverCheck i q := by decide +kernel
#print axioms cover_cert_chunk200
theorem cover_cert_chunk220 : ∀ (a : Fin 3) (q : Fin 11),
    let i : Fin 223 := ⟨a.val+220,by have := a.isLt; omega⟩
    coverCheck i q := by decide +kernel
#print axioms cover_cert_chunk220
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
