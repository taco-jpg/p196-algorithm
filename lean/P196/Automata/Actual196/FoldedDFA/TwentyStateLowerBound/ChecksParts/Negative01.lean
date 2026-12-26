import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.Data

/-! Immutable finite-check batch for witness indices [0, 24).
The original certificate and all word definitions are unchanged. -/
namespace Agent104.DFASafety.TwentyStateLowerBound
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem negative_transitions_batch01 :
    ∀ i : Fin 183, 0 ≤ i.val → i.val < 24 →
      checkBadChain (certificate.negative i).initial (certificate.negative i).tail = true := by
  decide +kernel

theorem negative_arithmetic_batch01 :
    ∀ i : Fin 183, 0 ≤ i.val → i.val < 24 →
      checkArithmeticTermination (archiveNegativeIntegers i) = true := by
  decide +kernel

#print axioms negative_transitions_batch01
#print axioms negative_arithmetic_batch01
end Agent104.DFASafety.TwentyStateLowerBound
