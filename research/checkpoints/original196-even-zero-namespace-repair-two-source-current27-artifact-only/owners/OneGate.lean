import VerticalCausalTransport
import VerticalDomainSafety
import VerticalBadReader

namespace Fusion196.VerticalStack
open Agent107.FoldedTransducer Agent107.FoldedDFA FoldedDecimal DecimalDigits

/-- Fixed-width causal death is itself an invariant. Only the genuine
initial scan must enter it; no general transition/reset search remains. -/
theorem actual_single_pair_causal_dead_safe {N : Nat} (M : DFA N) (j k : Nat)
    (c : Option Nat)
    (hinitSafe : ∀ ps u, StackInit M 7 ps u → LocalDomain M j ps u → ¬ Done M c ps u)
    (hinitDead : ∀ ps u rs v, StackInit M 7 ps u → LocalDomain M j ps u →
      LocalDomain M j rs v → DeleteStep M c ps u rs v → ¬ CausalPossible M k rs v)
    (n L : Nat) (q : Nat → Nat) (ha : Admissible L q)
    (hL : L/2=1) (hq : q 0=7) (hc : inputCenter L q=c) :
    ¬ M.accepts (iterateWord n L q) := by
  apply actual_single_pair_safe M j (fun ps u=>¬ CausalPossible M k ps u)
    7 c hinitSafe hinitDead ?_ ?_ n L q ha hL hq hc
  · intro ps u hd hp hf
    exact hp (finish_causal_possible M k (FinishAccepted.done hf))
  · intro ps u rs v hd hd' hp hs
    exact causal_dead_delete_closed M k hs hp

#print axioms actual_single_pair_causal_dead_safe

end Fusion196.VerticalStack
