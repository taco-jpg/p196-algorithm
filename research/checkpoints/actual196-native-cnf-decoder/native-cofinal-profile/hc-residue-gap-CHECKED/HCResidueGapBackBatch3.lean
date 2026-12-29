import HCResidueGapData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
theorem gap_back_128 : ∀ (a : Fin 16) (q : Fin 19),
    let b : Fin 223 := ⟨a.val+128,by have := a.isLt; omega⟩
    compact.step b q.val∈gapAnc → b∈gapAnc := by decide +kernel
#print axioms gap_back_128
theorem gap_back_144 : ∀ (a : Fin 16) (q : Fin 19),
    let b : Fin 223 := ⟨a.val+144,by have := a.isLt; omega⟩
    compact.step b q.val∈gapAnc → b∈gapAnc := by decide +kernel
#print axioms gap_back_144
theorem gap_back_160 : ∀ (a : Fin 16) (q : Fin 19),
    let b : Fin 223 := ⟨a.val+160,by have := a.isLt; omega⟩
    compact.step b q.val∈gapAnc → b∈gapAnc := by decide +kernel
#print axioms gap_back_160
theorem gap_back_176 : ∀ (a : Fin 16) (q : Fin 19),
    let b : Fin 223 := ⟨a.val+176,by have := a.isLt; omega⟩
    compact.step b q.val∈gapAnc → b∈gapAnc := by decide +kernel
#print axioms gap_back_176
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
