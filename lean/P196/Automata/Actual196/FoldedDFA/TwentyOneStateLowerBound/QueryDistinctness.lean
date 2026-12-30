import P196.Automata.Actual196.FoldedDFA.TwentyOneStateLowerBound.Comparisons
import P196.Automata.Actual196.FoldedDFA.NativeSamples.Negatives.Negative016

/-! Four distinct query states, using only existing accepted and rejected words. -/
namespace Agent104.DFASafety.TwentyOneStateLowerBound
open Agent107.FoldedTransducer Agent107.FoldedDFA FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem state613_ne_state411 {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩) :
    M.run M.start [6, 13] ≠ M.run M.start [4, 11] := by
  have hp : M.accepts ⟨[6, 13], none⟩ :=
    evidence_positive_accepted M hc hseed _ (by decide +kernel)
  have hn := negativeWord_rejected M hc hs 37
  change ¬ M.accepts ⟨[4, 11], none⟩ at hn
  exact common_suffix_distinguishes M [6, 13] [4, 11] [] (none) hp hn

theorem state613_ne_state13 {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩) :
    M.run M.start [6, 13] ≠ M.run M.start [13] := by
  have hp : M.accepts ⟨[6, 13], none⟩ :=
    evidence_positive_accepted M hc hseed _ (by decide +kernel)
  have hn := negativeWord_rejected M hc hs 53
  change ¬ M.accepts ⟨[13], none⟩ at hn
  exact common_suffix_distinguishes M [6, 13] [13] [] (none) hp hn

theorem state411_ne_state13 {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩) :
    M.run M.start [4, 11] ≠ M.run M.start [13] := by
  have hp : M.accepts ⟨[4, 11], some 14⟩ :=
    evidence_positive_accepted M hc hseed _ (by decide +kernel)
  have hn := negativeWord_rejected M hc hs 51
  change ¬ M.accepts ⟨[13], some 14⟩ at hn
  exact common_suffix_distinguishes M [4, 11] [13] [] (some 14) hp hn

theorem time19_ne_state613 {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩) :
    M.run M.start [6, 10, 4, 4, 6] ≠ M.run M.start [6, 13] := by
  exact comparison_distinguishes M hc hs hseed 75

theorem time19_ne_state411 {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩) :
    M.run M.start [6, 10, 4, 4, 6] ≠ M.run M.start [4, 11] := by
  exact comparison_distinguishes M hc hs hseed 72

theorem time19_ne_state13 {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩) :
    M.run M.start [6, 10, 4, 4, 6] ≠ M.run M.start [13] := by
  have hp : M.accepts ⟨[6, 10, 4, 4, 6], some 4⟩ :=
    evidence_positive_accepted M hc hseed _ (by decide +kernel)
  have hn : ¬ M.accepts ⟨[13], some 4⟩ :=
    badChain_rejected M hc hs
      NativeSamples.Negative016.row02.initial NativeSamples.Negative016.row02.tail
      NativeSamples.Negative016.row02_checked
  exact common_suffix_distinguishes M [6, 10, 4, 4, 6] [13] [] (some 4) hp hn

#print axioms state613_ne_state411
#print axioms state613_ne_state13
#print axioms state411_ne_state13
#print axioms time19_ne_state613
#print axioms time19_ne_state411
#print axioms time19_ne_state13
end Agent104.DFASafety.TwentyOneStateLowerBound
