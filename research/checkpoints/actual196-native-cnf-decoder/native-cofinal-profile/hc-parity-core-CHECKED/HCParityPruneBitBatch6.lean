import HCParityPruneBits
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
theorem parity_bit_step_210 : ∀ (a : Fin 10) (q : Fin 19),
  CompBitStep ⟨a.val+210,by have := a.isLt; omega⟩ q := by decide +kernel
#print axioms parity_bit_step_210
theorem parity_bit_step_220 : ∀ (a : Fin 3) (q : Fin 19),
  CompBitStep ⟨a.val+220,by have := a.isLt; omega⟩ q := by decide +kernel
#print axioms parity_bit_step_220
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
