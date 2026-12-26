import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.GenericMinimumStates
import P196.Automata.Actual196.FoldedDFA.Actual196Certificate

/-! Twenty TOTAL pair-reading states are necessary for an actual196-seeded,
globally closed, forbidden-word-avoiding folded DFA language.
This lower bound supplies no satisfying DFA and makes no optimality claim. -/
namespace Agent104.DFASafety.TwentyStateLowerBound
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The original Boolean one-hot/safety/Horn interface is retained exactly.
The bound counts every Fin N pair state, including any rejecting sink. -/
theorem twenty_states_of_boolean_certificate {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool)
    (rb : State → Fin N → Fin N → Bool)
    (hone : B.OneHot)
    (hsafety : checkSafetyRows B raw = true)
    (hhorn : checkHorn B.toDFA rb = true)
    (hseed : B.toDFA.accepts ⟨[7], some 18⟩) : 20 ≤ N := by
  apply twenty_states_for_actual196_folded_invariant B.toDFA
  · intro L q hAd ha
    exact horn_next_closed B.toDFA (fun s a b => rb s a b = true)
      ((checkHorn_iff B.toDFA rb).mp hhorn) L q hAd ha
  · intro L q hAd ha
    exact safety_rows_sound B raw hsafety hone L q hAd ha
  · exact hseed

theorem checkBooleanCertificate196_minimum_states {N : Nat}
    (B : BooleanDFA N) (raw : Fin N → MonitorState → Bool)
    (rb : State → Fin N → Fin N → Bool)
    (hcheck : checkBooleanCertificate196 B raw rb = true) : 20 ≤ N := by
  simp only [checkBooleanCertificate196, Bool.and_eq_true, and_assoc] at hcheck
  rcases hcheck with ⟨hone, hsafety, hhorn, hseed⟩
  exact twenty_states_of_boolean_certificate B raw rb
    ((checkOneHot_iff B).mp hone) hsafety hhorn
    ((checkActual196Seed_iff B).mp hseed)

#print axioms twenty_states_for_actual196_folded_invariant
#print axioms twenty_states_of_boolean_certificate
#print axioms checkBooleanCertificate196_minimum_states
#print axioms recovered_eleven_state_bound
end Agent104.DFASafety.TwentyStateLowerBound

