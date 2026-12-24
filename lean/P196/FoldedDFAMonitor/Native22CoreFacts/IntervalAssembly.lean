import P196.FoldedDFAMonitor.Native22CoreFacts.Assembly

namespace Agent104.DFASafety.Native22CoreFacts
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem finite_interval_join (P : Nat → Prop) (lo mid hi : Nat)
    (left : ∀ i, lo ≤ i → i < mid → P i)
    (right : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := by
  intro i hlo hhi
  by_cases h : i < mid
  · exact left i hlo h
  · exact right i (Nat.le_of_not_lt h) hhi

#print axioms finite_interval_join
end Agent104.DFASafety.Native22CoreFacts
