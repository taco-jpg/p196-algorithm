import P196.Automata.Actual196.FoldedDFA.TwentyOneStateLowerBound.ComparisonsData

/-! Check the76 saved distinctions and expose their original-DFA meaning. -/
namespace Agent104.DFASafety.TwentyOneStateLowerBound
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem comparisons_checked : ∀ i : Fin 76,
    positiveCompletion (comparison i) ∈ evidencePositiveWords ∧
    negativeCompletion (comparison i) = negativeWord (comparison i).negativeIndex := by
  decide +kernel

theorem selected_rows_checked : ∀ (q : Fin 4) (i : Fin 20),
    i ≠ forcedAnchor q →
      ((comparison (selectedRow q i)).positivePrefix = queryPrefix q ∧
       (comparison (selectedRow q i)).negativePrefix = comparisonOtherPrefix q i) ∨
      ((comparison (selectedRow q i)).negativePrefix = queryPrefix q ∧
       (comparison (selectedRow q i)).positivePrefix = comparisonOtherPrefix q i) := by
  decide +kernel

theorem evidence_positive_accepted {N : Nat} (M : DFA N) (hc : Closed M)
    (hseed : M.accepts ⟨[7], some 18⟩) :
    ∀ w ∈ evidencePositiveWords, M.accepts w := by
  intro w hw
  rcases List.mem_append.mp hw with h | h
  · exact checked_positive_words TwentyStateLowerBound.certificate
      TwentyStateLowerBound.certificate_checked M hc hseed w h
  · exact ActualPositiveSamples.ShortExtension19.new_words_accepted M hc hseed w h

theorem comparison_distinguishes {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩)
    (i : Fin 76) :
    M.run M.start (comparison i).positivePrefix ≠
      M.run M.start (comparison i).negativePrefix := by
  have hrow := comparisons_checked i
  have hp : M.accepts (positiveCompletion (comparison i)) :=
    evidence_positive_accepted M hc hseed _ hrow.1
  have hn : ¬ M.accepts (negativeCompletion (comparison i)) := by
    rw [hrow.2]
    exact negativeWord_rejected M hc hs (comparison i).negativeIndex
  exact common_suffix_distinguishes M _ _ _ _ hp hn

theorem query_distinguishes {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩)
    (q : Fin 4) (i : Fin 20) (hi : i ≠ forcedAnchor q) :
    M.run M.start (queryPrefix q) ≠
      M.run M.start (comparisonOtherPrefix q i) := by
  have hne := comparison_distinguishes M hc hs hseed (selectedRow q i)
  rcases selected_rows_checked q i hi with ⟨hp, hn⟩ | ⟨hn, hp⟩
  · simpa only [hp, hn] using hne
  · exact Ne.symm (by simpa only [hp, hn] using hne)

#print axioms comparisons_checked
#print axioms selected_rows_checked
#print axioms evidence_positive_accepted
#print axioms comparison_distinguishes
#print axioms query_distinguishes
end Agent104.DFASafety.TwentyOneStateLowerBound
