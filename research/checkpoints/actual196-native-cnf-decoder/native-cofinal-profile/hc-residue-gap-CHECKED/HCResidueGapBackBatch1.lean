import HCResidueGapData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
theorem gap_back_0 : ∀ (a : Fin 16) (q : Fin 19),
    let b : Fin 223 := ⟨a.val+0,by have := a.isLt; omega⟩
    compact.step b q.val∈gapAnc → b∈gapAnc := by decide +kernel
#print axioms gap_back_0
theorem gap_back_16 : ∀ (a : Fin 16) (q : Fin 19),
    let b : Fin 223 := ⟨a.val+16,by have := a.isLt; omega⟩
    compact.step b q.val∈gapAnc → b∈gapAnc := by decide +kernel
#print axioms gap_back_16
theorem gap_back_32 : ∀ (a : Fin 16) (q : Fin 19),
    let b : Fin 223 := ⟨a.val+32,by have := a.isLt; omega⟩
    compact.step b q.val∈gapAnc → b∈gapAnc := by decide +kernel
#print axioms gap_back_32
theorem gap_back_48 : ∀ (a : Fin 16) (q : Fin 19),
    let b : Fin 223 := ⟨a.val+48,by have := a.isLt; omega⟩
    compact.step b q.val∈gapAnc → b∈gapAnc := by decide +kernel
#print axioms gap_back_48
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
