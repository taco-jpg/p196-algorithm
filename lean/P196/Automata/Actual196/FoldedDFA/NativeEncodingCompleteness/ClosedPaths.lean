import P196.Automata.Actual196.FoldedDFA.FinitePrefixCertificate.Core
import P196.Automata.FoldedTransducer.ExactGraph.TransducerInput
import P196.Automata.FoldedTransducer.ExactGraph.TransducerOutput

/-! Converse semantics for the already verified literal folded transducer.
The unread high half is reconstructed by the existing input theorem.
No equivalence with the separate native vendor implementation is assumed. -/
namespace Agent104.DFASafety.NativeEncodingCompleteness
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Original language closure implies every complete accepting-path obligation,
even when the unread input coefficients have not been assumed symmetric. -/
theorem closed_accepting_path {N : Nat} (M : DFA N) (hc : Closed M)
    (L : Nat) (q : Nat → Nat) (p : Nat → State)
    (hp : Accepts L q p) (ha : M.accepts (foldPrefix L q)) :
    M.accepts (pathOutput L q p) := by
  have had := reconstructed_admissible L q p hp
  have hp' := (accepts_symmetrize L q p).2 hp
  have ha' : M.accepts (foldPrefix L (symmetrize L q)) := by
    simpa only [foldPrefix_symmetrize] using ha
  have hout := hc L (symmetrize L q) had ha'
  rw [← accepting_output L (symmetrize L q) p had hp'] at hout
  simpa only [pathOutput_symmetrize] using hout

/-- This converse uses the existing actual path and exact output theorem. -/
theorem closed_iff_accepting_paths {N : Nat} (M : DFA N) :
    Closed M ↔
      ∀ L q p, Accepts L q p →
        M.accepts (foldPrefix L q) → M.accepts (pathOutput L q p) := by
  constructor
  · exact closed_accepting_path M
  · intro h L q had ha
    have hout := h L q (actualState L q) (actual_accepts L q had) ha
    simpa only [actual_output L q had] using hout

#print axioms closed_accepting_path
#print axioms closed_iff_accepting_paths
end Agent104.DFASafety.NativeEncodingCompleteness
