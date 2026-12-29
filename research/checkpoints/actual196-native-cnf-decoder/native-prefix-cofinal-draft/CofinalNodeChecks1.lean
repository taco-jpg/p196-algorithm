import CofinalNodeData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedTransducer Agent107.FoldedDFA.Encoding
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem reach_cert_chunk0 : ∀ (a : Fin 40),
    let i : Fin 527 := ⟨a.val+0,by have := a.isLt; omega⟩
    reachCheck i := by decide +kernel
#print axioms reach_cert_chunk0
theorem reach_cert_chunk40 : ∀ (a : Fin 40),
    let i : Fin 527 := ⟨a.val+40,by have := a.isLt; omega⟩
    reachCheck i := by decide +kernel
#print axioms reach_cert_chunk40
theorem reach_cert_chunk80 : ∀ (a : Fin 40),
    let i : Fin 527 := ⟨a.val+80,by have := a.isLt; omega⟩
    reachCheck i := by decide +kernel
#print axioms reach_cert_chunk80
theorem reach_cert_chunk120 : ∀ (a : Fin 40),
    let i : Fin 527 := ⟨a.val+120,by have := a.isLt; omega⟩
    reachCheck i := by decide +kernel
#print axioms reach_cert_chunk120
theorem reach_cert_chunk160 : ∀ (a : Fin 40),
    let i : Fin 527 := ⟨a.val+160,by have := a.isLt; omega⟩
    reachCheck i := by decide +kernel
#print axioms reach_cert_chunk160
theorem reach_cert_chunk200 : ∀ (a : Fin 40),
    let i : Fin 527 := ⟨a.val+200,by have := a.isLt; omega⟩
    reachCheck i := by decide +kernel
#print axioms reach_cert_chunk200
theorem reach_cert_chunk240 : ∀ (a : Fin 40),
    let i : Fin 527 := ⟨a.val+240,by have := a.isLt; omega⟩
    reachCheck i := by decide +kernel
#print axioms reach_cert_chunk240
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
