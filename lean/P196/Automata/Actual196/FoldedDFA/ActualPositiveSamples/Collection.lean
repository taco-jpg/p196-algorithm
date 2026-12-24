import P196.Automata.Actual196.FoldedDFA.ActualPositiveSamples.EarlyCheckpoints
import P196.Automata.Actual196.FoldedDFA.ActualPositiveSamples.MiddleCheckpoints
import P196.Automata.Actual196.FoldedDFA.ActualPositiveSamples.LateCheckpoints
import P196.Automata.Actual196.FoldedDFA.ActualPositiveSamples.ShortExtension19

/-! Exact acceptance provenance for the saved 22-positive dataset and its 31-positive extension.
The only hypotheses are original folded closure and acceptance of the actual 196 seed. -/
namespace Agent104.DFASafety.ActualPositiveSamples
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate TwentyStateLowerBound
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def checkpointWords : List Word :=
  [word105, word155, word205, word255, word305, word355, word405, word455, word505, word555, word602]

theorem checkpointWords_accepted {N : Nat} (M : DFA N) (hc : Closed M)
    (hseed : M.accepts ⟨[7], some 18⟩) :
    ∀ w ∈ checkpointWords, M.accepts w := by
  intro w hw
  simp only [checkpointWords, List.mem_cons, List.mem_nil_iff, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact word105_accepted M hc hseed
  · exact word155_accepted M hc hseed
  · exact word205_accepted M hc hseed
  · exact word255_accepted M hc hseed
  · exact word305_accepted M hc hseed
  · exact word355_accepted M hc hseed
  · exact word405_accepted M hc hseed
  · exact word455_accepted M hc hseed
  · exact word505_accepted M hc hseed
  · exact word555_accepted M hc hseed
  · exact word602_accepted M hc hseed

def saved22Words : List Word := positiveWords certificate ++ checkpointWords

theorem saved22Words_accepted {N : Nat} (M : DFA N) (hc : Closed M)
    (hseed : M.accepts ⟨[7], some 18⟩) :
    ∀ w ∈ saved22Words, M.accepts w := by
  intro w hw
  rcases List.mem_append.mp hw with h | h
  · exact checked_positive_words certificate certificate_checked M hc hseed w h
  · exact checkpointWords_accepted M hc hseed w h

def saved31Words : List Word := saved22Words ++ ShortExtension19.newWords

theorem saved31Words_accepted {N : Nat} (M : DFA N) (hc : Closed M)
    (hseed : M.accepts ⟨[7], some 18⟩) :
    ∀ w ∈ saved31Words, M.accepts w := by
  intro w hw
  rcases List.mem_append.mp hw with h | h
  · exact saved22Words_accepted M hc hseed w h
  · exact ShortExtension19.new_words_accepted M hc hseed w h

#print axioms checkpointWords_accepted
#print axioms saved22Words_accepted
#print axioms saved31Words_accepted
end Agent104.DFASafety.ActualPositiveSamples
