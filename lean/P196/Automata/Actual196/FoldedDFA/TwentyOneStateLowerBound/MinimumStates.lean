import P196.Automata.Actual196.FoldedDFA.TwentyOneStateLowerBound.Coverage
import P196.Automata.Actual196.FoldedDFA.TwentyOneStateLowerBound.Comparisons

/-! Twenty states cannot satisfy the original full-word closure, safety,
and actual196 seed premises. The contradiction uses actual times0 through19,
the saved finite distinctions, and one checked full-word transition.
No satisfying invariant, optimal state count, or P196 resolution is asserted. -/
namespace Agent104.DFASafety.TwentyOneStateLowerBound
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem state613_eq_anchor {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩)
    (hN : N ≤ 20) : M.run M.start [6, 13] = anchor M 19 := by
  apply forced_anchor M hc hs hseed hN [6, 13] 19
  intro i hi
  have h := query_distinguishes M hc hs hseed 0 i hi
  change M.run M.start [6, 13] ≠ anchor M i at h
  exact h

theorem state411_eq_anchor {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩)
    (hN : N ≤ 20) : M.run M.start [4, 11] = anchor M 16 := by
  apply forced_anchor M hc hs hseed hN [4, 11] 16
  intro i hi
  have h := query_distinguishes M hc hs hseed 1 i hi
  change M.run M.start [4, 11] ≠ anchor M i at h
  exact h

theorem state13_eq_anchor {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩)
    (hN : N ≤ 20) : M.run M.start [13] = anchor M 17 := by
  apply forced_anchor M hc hs hseed hN [13] 17
  intro i hi
  have h := query_distinguishes M hc hs hseed 2 i hi
  change M.run M.start [13] ≠ anchor M i at h
  exact h

theorem time19_state_eq_anchor {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩)
    (hN : N ≤ 20) :
    M.run M.start [6, 10, 4, 4, 6] = anchor M 10 := by
  have h16 := state411_eq_anchor M hc hs hseed hN
  have h19 := state613_eq_anchor M hc hs hseed hN
  apply forced_anchor M hc hs hseed hN [6, 10, 4, 4, 6] 10
  intro i hi
  have h := query_distinguishes M hc hs hseed 3 i hi
  change M.run M.start [6, 10, 4, 4, 6] ≠
    M.run M.start (comparisonOtherPrefix 3 i) at h
  by_cases hi16 : i.val = 16
  · have he : i = (16 : Fin 20) := Fin.ext hi16
    subst i
    change M.run M.start [6, 10, 4, 4, 6] ≠ M.run M.start [4, 11] at h
    intro heq
    exact h (heq.trans h16.symm)
  · by_cases hi19 : i.val = 19
    · have he : i = (19 : Fin 20) := Fin.ext hi19
      subst i
      change M.run M.start [6, 10, 4, 4, 6] ≠ M.run M.start [6, 13] at h
      intro heq
      exact h (heq.trans h19.symm)
    · simpa [comparisonOtherPrefix, hi16, hi19, anchor] using h

theorem transfer_word_ready : Ready ⟨[18, 7], some 4⟩ := by
  decide +kernel

theorem transfer_word_step :
    stepWord ⟨[18, 7], some 4⟩ = ⟨[9, 16, 11], none⟩ := by
  decide +kernel

theorem no_at_most_twenty_states {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩)
    (hN : N ≤ 20) : False := by
  have htime := time19_state_eq_anchor M hc hs hseed hN
  change M.run M.start [6, 10, 4, 4, 6] = M.run M.start [18, 7] at htime
  have h19 : M.accepts ⟨[6, 10, 4, 4, 6], some 4⟩ :=
    ActualPositiveSamples.ShortExtension19.new_words_accepted M hc hseed _
      (by decide +kernel)
  have htransfer : M.accepts ⟨[18, 7], some 4⟩ := by
    change M.final (M.run M.start [18, 7]) (some 4) = true
    rw [← htime]
    exact h19
  have hnext := ready_step_accepted M hc transfer_word_ready htransfer
  rw [transfer_word_step] at hnext
  have h13 := state13_eq_anchor M hc hs hseed hN
  change M.run M.start [13] = M.run M.start [9, 16] at h13
  have hne := common_suffix_distinguishes M [9, 16] [13] [11] none
    hnext (final_negative_rejected M hc hs)
  exact hne h13.symm

/-- At least21 TOTAL pair-reading states are necessary under exactly the
original full-word Closed/Safe/actual196-seed interface. -/
theorem twenty_one_states_for_actual196_folded_invariant {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩) :
    21 ≤ N := by
  by_cases h : 21 ≤ N
  · exact h
  · exact False.elim (no_at_most_twenty_states M hc hs hseed (by omega))

#print axioms state613_eq_anchor
#print axioms state411_eq_anchor
#print axioms state13_eq_anchor
#print axioms time19_state_eq_anchor
#print axioms transfer_word_ready
#print axioms transfer_word_step
#print axioms no_at_most_twenty_states
#print axioms twenty_one_states_for_actual196_folded_invariant
end Agent104.DFASafety.TwentyOneStateLowerBound
