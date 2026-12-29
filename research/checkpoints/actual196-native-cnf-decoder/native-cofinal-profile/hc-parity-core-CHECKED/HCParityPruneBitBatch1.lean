import HCParityPruneBits
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
theorem parity_bit_step_10 : ∀ (a : Fin 10) (q : Fin 19),
  CompBitStep ⟨a.val+10,by have := a.isLt; omega⟩ q := by decide +kernel
#print axioms parity_bit_step_10
theorem parity_bit_step_20 : ∀ (a : Fin 10) (q : Fin 19),
  CompBitStep ⟨a.val+20,by have := a.isLt; omega⟩ q := by decide +kernel
#print axioms parity_bit_step_20
theorem parity_bit_step_30 : ∀ (a : Fin 10) (q : Fin 19),
  CompBitStep ⟨a.val+30,by have := a.isLt; omega⟩ q := by decide +kernel
#print axioms parity_bit_step_30
theorem parity_bit_step_40 : ∀ (a : Fin 10) (q : Fin 19),
  CompBitStep ⟨a.val+40,by have := a.isLt; omega⟩ q := by decide +kernel
#print axioms parity_bit_step_40
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
