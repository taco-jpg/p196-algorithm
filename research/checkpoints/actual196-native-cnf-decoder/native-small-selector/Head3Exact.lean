import Head3Layer2
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head3Data
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open NativeVendor Fusion196.Forward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem second_selector_exact (w : Word) :
    min2.accepts w ↔ ∀ v, Link w v → ∀ z, Link v z → head3.accepts z := by
  rw [selector2_exact]
  constructor
  · intro h v hv
    exact (selector1_exact v).1 (h v hv)
  · intro h v hv
    exact (selector1_exact v).2 (h v hv)
#print axioms second_selector_exact
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head3Data
