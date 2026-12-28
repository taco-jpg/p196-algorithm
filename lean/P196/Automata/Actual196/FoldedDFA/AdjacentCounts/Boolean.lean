import P196.Automata.Actual196.FoldedDFA.AdjacentCounts.PhaseFour
import P196.Automata.Actual196.FoldedDFA.AdjacentCounts.EightEnds

/-! Generated arithmetic data. Every transition and substitution is checked in Lean. -/
namespace Fusion196.LocalCounts
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 50000

/-- Both restrictions hold for every passing automaton, independently of its size. -/
theorem both_required {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    (¬ Stable 4 4 9999 20 B.toDFA.accepts) ∧ (¬ Stable 8 1 9 27 B.toDFA.accepts) :=
  ⟨excludesPhaseFour (of_boolean B raw rb pass), excludesEightEnds (of_boolean B raw rb pass)⟩

#print axioms both_required

end Fusion196.LocalCounts
