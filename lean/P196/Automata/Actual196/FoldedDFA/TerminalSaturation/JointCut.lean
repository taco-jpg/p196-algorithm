import P196.Automata.Actual196.FoldedDFA.TerminalSaturation.Boolean
import P196.Automata.Actual196.FoldedDFA.FortyFiveStateLowerBound.Core

namespace Fusion196.TerminalSaturation
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
open Fusion196.FortyFive
set_option autoImplicit false

/-- A finite path refuting simultaneous prefix equalities becomes a
reusable disjunction of prefix inequalities. No final bits occur in
the conclusion. -/
theorem joint_path_cut {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true)
    (eqs : List (P × P)) (w : Word) (moves : List JointMove)
    (start : w ∈ starts) (ok : replay eqs w moves = true) :
    ∃ k ∈ eqs, B.toDFA.run B.toDFA.start k.1 ≠ B.toDFA.run B.toDFA.start k.2 := by
  classical
  by_cases h : ∃ k ∈ eqs, B.toDFA.run B.toDFA.start k.1 ≠ B.toDFA.run B.toDFA.start k.2
  · exact h
  · have he : ∀ k ∈ eqs, B.toDFA.run B.toDFA.start k.1 = B.toDFA.run B.toDFA.start k.2 := by
      intro k hk
      by_cases same : B.toDFA.run B.toDFA.start k.1 = B.toDFA.run B.toDFA.start k.2
      · exact same
      · exact False.elim (h ⟨k,hk,same⟩)
    simp only [checkBooleanCertificate196, Bool.and_eq_true, and_assoc] at pass
    rcases pass with ⟨hot, hs, hc, hseed⟩
    have closed := horn_next_closed B.toDFA _ ((checkHorn_iff B.toDFA rb).mp hc)
    have safe := safety_rows_sound B raw hs ((checkOneHot_iff B).mp hot)
    exact False.elim (replay_sound B.toDFA closed safe eqs he w moves ok
      (starts_accepted B.toDFA closed ((checkActual196Seed_iff B).mp hseed) w start))

#print axioms joint_path_cut
end Fusion196.TerminalSaturation
