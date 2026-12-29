import CombinedCrossData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 40000
theorem cross_mask_gate_11_16 : ∀ (a : Fin 2), let q : Fin 19 := ⟨a.val+16,by have := a.isLt; omega⟩; CrossMaskGate 11 q := by decide +kernel
#print axioms cross_mask_gate_11_16
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
