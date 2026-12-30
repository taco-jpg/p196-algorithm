import P196.Automata.Actual196.FoldedDFA.TwentyOneStateLowerBound.MinimumStates

/-! A necessary state constraint for every finite full-word invariant of196.
This extracts the two final state identifications from the verified21-state
contradiction. It places no upper bound on the number of states and does not
assert either identification separately impossible. No new trajectory or
search is used. -/
namespace Agent104.DFASafety.TwentyOneStateLowerBound
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Accepting the checked transfer word forces the two indicated prefixes
to reach different states, under the original closure and safety premises. -/
theorem transfer_acceptance_separates_prefixes {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M)
    (htransfer : M.accepts ⟨[18, 7], some 4⟩) :
    M.run M.start [13] ≠ M.run M.start [9, 16] := by
  have hnext := ready_step_accepted M hc transfer_word_ready htransfer
  rw [transfer_word_step] at hnext
  have hne := common_suffix_distinguishes M [9, 16] [13] [11] none
    hnext (final_negative_rejected M hc hs)
  intro heq
  exact hne heq.symm

/-- For every state count, the original actual196 invariant premises forbid
the simultaneous pair of state identifications used in the21-state proof. -/
theorem actual196_necessary_state_disjunction {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) :
    M.run M.start [13] ≠ M.run M.start [9, 16] ∨
    M.run M.start [6, 10, 4, 4, 6] ≠ M.run M.start [18, 7] := by
  by_cases htime :
      M.run M.start [6, 10, 4, 4, 6] = M.run M.start [18, 7]
  · apply Or.inl
    apply transfer_acceptance_separates_prefixes M hc hs
    have h19 : M.accepts ⟨[6, 10, 4, 4, 6], some 4⟩ :=
      ActualPositiveSamples.ShortExtension19.new_words_accepted M hc hseed _
        (by decide +kernel)
    change M.final (M.run M.start [18, 7]) (some 4) = true
    rw [← htime]
    exact h19
  · exact Or.inr htime

#print axioms transfer_acceptance_separates_prefixes
#print axioms actual196_necessary_state_disjunction
end Agent104.DFASafety.TwentyOneStateLowerBound
