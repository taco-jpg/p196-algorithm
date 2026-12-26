import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.Data

/-! Immutable finite-check batch for witness indices [48, 72).
The original certificate and all word definitions are unchanged. -/
namespace Agent104.DFASafety.TwentyStateLowerBound
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem negative_transitions_batch03 :
    ∀ i : Fin 183, 48 ≤ i.val → i.val < 72 →
      checkBadChain (certificate.negative i).initial (certificate.negative i).tail = true := by
  decide +kernel

theorem negative_arithmetic_batch03 :
    ∀ i : Fin 183, 48 ≤ i.val → i.val < 72 →
      checkArithmeticTermination (archiveNegativeIntegers i) = true := by
  decide +kernel

#print axioms negative_transitions_batch03
#print axioms negative_arithmetic_batch03
end Agent104.DFASafety.TwentyStateLowerBound
