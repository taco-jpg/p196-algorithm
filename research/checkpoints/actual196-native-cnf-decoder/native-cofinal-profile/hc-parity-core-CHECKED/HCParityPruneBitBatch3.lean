import HCParityPruneBits
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
theorem parity_bit_step_90 : ∀ (a : Fin 10) (q : Fin 19),
  CompBitStep ⟨a.val+90,by have := a.isLt; omega⟩ q := by decide +kernel
#print axioms parity_bit_step_90
theorem parity_bit_step_100 : ∀ (a : Fin 10) (q : Fin 19),
  CompBitStep ⟨a.val+100,by have := a.isLt; omega⟩ q := by decide +kernel
#print axioms parity_bit_step_100
theorem parity_bit_step_110 : ∀ (a : Fin 10) (q : Fin 19),
  CompBitStep ⟨a.val+110,by have := a.isLt; omega⟩ q := by decide +kernel
#print axioms parity_bit_step_110
theorem parity_bit_step_120 : ∀ (a : Fin 10) (q : Fin 19),
  CompBitStep ⟨a.val+120,by have := a.isLt; omega⟩ q := by decide +kernel
#print axioms parity_bit_step_120
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
