import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core

namespace Agent104.DFASafety.Native22CoreFacts
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem finite_block_apply (P : Nat → Prop) (offset size : Nat)
    (hf : ∀ j : Fin size, P (offset + j.val))
    (i : Nat) (hlo : offset ≤ i) (hhi : i < offset + size) : P i := by
  have he : offset + (i - offset) = i := by omega
  have hx := hf ⟨i - offset, by omega⟩
  exact he ▸ hx

#print axioms finite_block_apply
end Agent104.DFASafety.Native22CoreFacts
