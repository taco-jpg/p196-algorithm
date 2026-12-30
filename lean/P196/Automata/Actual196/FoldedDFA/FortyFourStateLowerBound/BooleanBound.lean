import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Joined
import P196.Automata.Actual196.FoldedDFA.Actual196Certificate

namespace Fusion196
open Agent104.DFASafety Agent107.FoldedTransducer
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
set_option autoImplicit false
set_option Elab.async false

/-- Necessary size for any input passing the original four-part Boolean check. -/
theorem passing_requires_43 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool)
    (rb : State → Fin N → Fin N → Bool)
    (hcheck : checkBooleanCertificate196 B raw rb = true) :
    43 ≤ N := by
  simp only [checkBooleanCertificate196, Bool.and_eq_true, and_assoc] at hcheck
  rcases hcheck with ⟨hone, hsafety, hhorn, hseed⟩
  exact any_actual196_invariant_needs_43_states B.toDFA
    (horn_next_closed B.toDFA (fun s a b => rb s a b = true)
      ((checkHorn_iff B.toDFA rb).mp hhorn))
    (safety_rows_sound B raw hsafety ((checkOneHot_iff B).mp hone))
    ((checkActual196Seed_iff B).mp hseed)

#print axioms passing_requires_43
end Fusion196
