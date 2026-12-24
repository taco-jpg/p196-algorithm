import P196.FoldedDFAMonitor.TwentyOneStateLowerBound.NegativeParts.Part01
import P196.FoldedDFAMonitor.TwentyOneStateLowerBound.NegativeParts.Part02
import P196.FoldedDFAMonitor.TwentyOneStateLowerBound.NegativeParts.Part03
import P196.FoldedDFAMonitor.TwentyStateLowerBound.Checks

/-! Exact saved finite evidence for the compact twenty-state contradiction.
The final palindrome is omitted: its predecessor supplies the forbidden word. -/
namespace Agent104.DFASafety.TwentyOneStateLowerBound
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def negativeWords : List Word := [⟨[6, 13, 2], none⟩, ⟨[2, 15], none⟩, ⟨[6, 13, 10], none⟩, ⟨[1, 7], none⟩, ⟨[10, 6], none⟩, ⟨[10], none⟩, ⟨[18], none⟩, ⟨[6, 13, 7], some 18⟩, ⟨[9, 3], none⟩, ⟨[9], none⟩, ⟨[18, 7], none⟩, ⟨[4], none⟩, ⟨[6], none⟩, ⟨[7], none⟩, ⟨[15], none⟩, ⟨[1], none⟩, ⟨[10, 6, 14], none⟩, ⟨[6, 13, 7], none⟩, ⟨[5], none⟩, ⟨[4, 11, 2], none⟩, ⟨[4, 11, 3, 2], none⟩, ⟨[4, 11, 10], none⟩, ⟨[4, 11, 11, 10], none⟩, ⟨[4, 11, 14], some 14⟩, ⟨[10], some 14⟩, ⟨[18], some 14⟩, ⟨[], some 14⟩, ⟨[4, 11], some 10⟩, ⟨[4, 11, 3], some 10⟩, ⟨[4, 11], some 0⟩, ⟨[4], some 14⟩, ⟨[4, 11, 13], none⟩, ⟨[7], some 14⟩, ⟨[15], some 14⟩, ⟨[1], some 14⟩, ⟨[9, 16], some 14⟩, ⟨[5], some 14⟩, ⟨[4, 11], none⟩, ⟨[13, 2], none⟩, ⟨[13, 3, 2], none⟩, ⟨[13, 10], none⟩, ⟨[1, 7, 7], none⟩, ⟨[13, 14], some 14⟩, ⟨[13, 6, 14], some 14⟩, ⟨[9, 3, 7], none⟩, ⟨[9, 7], none⟩, ⟨[13], some 0⟩, ⟨[4, 7], none⟩, ⟨[6, 7], none⟩, ⟨[7, 7], none⟩, ⟨[13], some 16⟩, ⟨[13], some 14⟩, ⟨[5, 7], none⟩, ⟨[13], none⟩, ⟨[2, 15, 3], some 4⟩, ⟨[2, 15], some 4⟩, ⟨[1, 7, 11], some 4⟩, ⟨[1, 7], some 4⟩, ⟨[10, 6], some 4⟩, ⟨[10], some 4⟩, ⟨[18], some 4⟩, ⟨[], some 4⟩, ⟨[9, 3], some 4⟩, ⟨[9], some 4⟩, ⟨[4], some 4⟩, ⟨[6], some 4⟩, ⟨[7], some 4⟩, ⟨[15], some 4⟩, ⟨[1], some 4⟩, ⟨[4, 11], some 4⟩, ⟨[9, 16], some 4⟩, ⟨[5], some 4⟩, ⟨[6, 13], some 4⟩, ⟨[13, 11], none⟩]

def negativeWord (i : Fin 74) : Word :=
  negativeWords.getD i.val ⟨[], none⟩

theorem negativeWord_mem_checked :
    ∀ i : Fin 74, negativeWord i ∈ negativeWords := by
  decide +kernel

private theorem all_negativeWords_rejected {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) :
    ∀ w ∈ negativeWords, ¬ M.accepts w := by
  intro w hw
  change w ∈ [⟨[6, 13, 2], none⟩, ⟨[2, 15], none⟩, ⟨[6, 13, 10], none⟩, ⟨[1, 7], none⟩, ⟨[10, 6], none⟩, ⟨[10], none⟩, ⟨[18], none⟩, ⟨[6, 13, 7], some 18⟩, ⟨[9, 3], none⟩, ⟨[9], none⟩, ⟨[18, 7], none⟩, ⟨[4], none⟩, ⟨[6], none⟩, ⟨[7], none⟩, ⟨[15], none⟩, ⟨[1], none⟩, ⟨[10, 6, 14], none⟩, ⟨[6, 13, 7], none⟩, ⟨[5], none⟩, ⟨[4, 11, 2], none⟩, ⟨[4, 11, 3, 2], none⟩, ⟨[4, 11, 10], none⟩, ⟨[4, 11, 11, 10], none⟩, ⟨[4, 11, 14], some 14⟩, ⟨[10], some 14⟩, ⟨[18], some 14⟩, ⟨[], some 14⟩, ⟨[4, 11], some 10⟩, ⟨[4, 11, 3], some 10⟩, ⟨[4, 11], some 0⟩, ⟨[4], some 14⟩, ⟨[4, 11, 13], none⟩, ⟨[7], some 14⟩, ⟨[15], some 14⟩, ⟨[1], some 14⟩, ⟨[9, 16], some 14⟩, ⟨[5], some 14⟩, ⟨[4, 11], none⟩, ⟨[13, 2], none⟩, ⟨[13, 3, 2], none⟩, ⟨[13, 10], none⟩, ⟨[1, 7, 7], none⟩, ⟨[13, 14], some 14⟩, ⟨[13, 6, 14], some 14⟩, ⟨[9, 3, 7], none⟩, ⟨[9, 7], none⟩, ⟨[13], some 0⟩, ⟨[4, 7], none⟩, ⟨[6, 7], none⟩, ⟨[7, 7], none⟩, ⟨[13], some 16⟩, ⟨[13], some 14⟩, ⟨[5, 7], none⟩, ⟨[13], none⟩, ⟨[2, 15, 3], some 4⟩, ⟨[2, 15], some 4⟩, ⟨[1, 7, 11], some 4⟩, ⟨[1, 7], some 4⟩, ⟨[10, 6], some 4⟩, ⟨[10], some 4⟩, ⟨[18], some 4⟩, ⟨[], some 4⟩, ⟨[9, 3], some 4⟩, ⟨[9], some 4⟩, ⟨[4], some 4⟩, ⟨[6], some 4⟩, ⟨[7], some 4⟩, ⟨[15], some 4⟩, ⟨[1], some 4⟩, ⟨[4, 11], some 4⟩, ⟨[9, 16], some 4⟩, ⟨[5], some 4⟩, ⟨[6, 13], some 4⟩, ⟨[13, 11], none⟩] at hw
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs NegativeParts.Part01.row00.initial NegativeParts.Part01.row00.tail
      (NegativeParts.Part01.rows_checked _ (by decide +kernel))
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs _ _
      (TwentyStateLowerBound.negative_transitions_checked ⟨35, by decide⟩)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs NegativeParts.Part01.row02.initial NegativeParts.Part01.row02.tail
      (NegativeParts.Part01.rows_checked _ (by decide +kernel))
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs _ _
      (TwentyStateLowerBound.negative_transitions_checked ⟨68, by decide⟩)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs _ _
      (TwentyStateLowerBound.negative_transitions_checked ⟨83, by decide⟩)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs _ _
      (TwentyStateLowerBound.negative_transitions_checked ⟨40, by decide⟩)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs _ _
      (TwentyStateLowerBound.negative_transitions_checked ⟨108, by decide⟩)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs NegativeParts.Part01.row07.initial NegativeParts.Part01.row07.tail
      (NegativeParts.Part01.rows_checked _ (by decide +kernel))
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs _ _
      (TwentyStateLowerBound.negative_transitions_checked ⟨131, by decide⟩)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs _ _
      (TwentyStateLowerBound.negative_transitions_checked ⟨141, by decide⟩)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs _ _
      (TwentyStateLowerBound.negative_transitions_checked ⟨106, by decide⟩)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs _ _
      (TwentyStateLowerBound.negative_transitions_checked ⟨156, by decide⟩)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs _ _
      (TwentyStateLowerBound.negative_transitions_checked ⟨163, by decide⟩)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs _ _
      (TwentyStateLowerBound.negative_transitions_checked ⟨118, by decide⟩)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs NegativeParts.Part01.row14.initial NegativeParts.Part01.row14.tail
      (NegativeParts.Part01.rows_checked _ (by decide +kernel))
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs _ _
      (TwentyStateLowerBound.negative_transitions_checked ⟨176, by decide⟩)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs NegativeParts.Part01.row16.initial NegativeParts.Part01.row16.tail
      (NegativeParts.Part01.rows_checked _ (by decide +kernel))
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs NegativeParts.Part01.row17.initial NegativeParts.Part01.row17.tail
      (NegativeParts.Part01.rows_checked _ (by decide +kernel))
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs _ _
      (TwentyStateLowerBound.negative_transitions_checked ⟨182, by decide⟩)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs NegativeParts.Part01.row19.initial NegativeParts.Part01.row19.tail
      (NegativeParts.Part01.rows_checked _ (by decide +kernel))
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs NegativeParts.Part01.row20.initial NegativeParts.Part01.row20.tail
      (NegativeParts.Part01.rows_checked _ (by decide +kernel))
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs _ _
      (TwentyStateLowerBound.negative_transitions_checked ⟨60, by decide⟩)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs NegativeParts.Part01.row22.initial NegativeParts.Part01.row22.tail
      (NegativeParts.Part01.rows_checked _ (by decide +kernel))
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs NegativeParts.Part01.row23.initial NegativeParts.Part01.row23.tail
      (NegativeParts.Part01.rows_checked _ (by decide +kernel))
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs _ _
      (TwentyStateLowerBound.negative_transitions_checked ⟨94, by decide⟩)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs _ _
      (TwentyStateLowerBound.negative_transitions_checked ⟨105, by decide⟩)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs _ _
      (TwentyStateLowerBound.negative_transitions_checked ⟨117, by decide⟩)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs NegativeParts.Part01.row27.initial NegativeParts.Part01.row27.tail
      (NegativeParts.Part01.rows_checked _ (by decide +kernel))
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs NegativeParts.Part01.row28.initial NegativeParts.Part01.row28.tail
      (NegativeParts.Part01.rows_checked _ (by decide +kernel))
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs NegativeParts.Part01.row29.initial NegativeParts.Part01.row29.tail
      (NegativeParts.Part01.rows_checked _ (by decide +kernel))
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs _ _
      (TwentyStateLowerBound.negative_transitions_checked ⟨153, by decide⟩)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs NegativeParts.Part01.row31.initial NegativeParts.Part01.row31.tail
      (NegativeParts.Part01.rows_checked _ (by decide +kernel))
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs _ _
      (TwentyStateLowerBound.negative_transitions_checked ⟨166, by decide⟩)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs _ _
      (TwentyStateLowerBound.negative_transitions_checked ⟨170, by decide⟩)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs _ _
      (TwentyStateLowerBound.negative_transitions_checked ⟨174, by decide⟩)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs _ _
      (TwentyStateLowerBound.negative_transitions_checked ⟨177, by decide⟩)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs _ _
      (TwentyStateLowerBound.negative_transitions_checked ⟨178, by decide⟩)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs NegativeParts.Part01.row37.initial NegativeParts.Part01.row37.tail
      (NegativeParts.Part01.rows_checked _ (by decide +kernel))
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs NegativeParts.Part01.row38.initial NegativeParts.Part01.row38.tail
      (NegativeParts.Part01.rows_checked _ (by decide +kernel))
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs NegativeParts.Part02.row39.initial NegativeParts.Part02.row39.tail
      (NegativeParts.Part02.rows_checked _ (by decide +kernel))
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs NegativeParts.Part02.row40.initial NegativeParts.Part02.row40.tail
      (NegativeParts.Part02.rows_checked _ (by decide +kernel))
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs _ _
      (TwentyStateLowerBound.negative_transitions_checked ⟨66, by decide⟩)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs NegativeParts.Part02.row42.initial NegativeParts.Part02.row42.tail
      (NegativeParts.Part02.rows_checked _ (by decide +kernel))
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs NegativeParts.Part02.row43.initial NegativeParts.Part02.row43.tail
      (NegativeParts.Part02.rows_checked _ (by decide +kernel))
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs _ _
      (TwentyStateLowerBound.negative_transitions_checked ⟨129, by decide⟩)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs _ _
      (TwentyStateLowerBound.negative_transitions_checked ⟨139, by decide⟩)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs NegativeParts.Part02.row46.initial NegativeParts.Part02.row46.tail
      (NegativeParts.Part02.rows_checked _ (by decide +kernel))
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs _ _
      (TwentyStateLowerBound.negative_transitions_checked ⟨154, by decide⟩)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs _ _
      (TwentyStateLowerBound.negative_transitions_checked ⟨161, by decide⟩)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs _ _
      (TwentyStateLowerBound.negative_transitions_checked ⟨167, by decide⟩)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs NegativeParts.Part02.row50.initial NegativeParts.Part02.row50.tail
      (NegativeParts.Part02.rows_checked _ (by decide +kernel))
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs NegativeParts.Part02.row51.initial NegativeParts.Part02.row51.tail
      (NegativeParts.Part02.rows_checked _ (by decide +kernel))
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs _ _
      (TwentyStateLowerBound.negative_transitions_checked ⟨180, by decide⟩)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs _ _
      (TwentyStateLowerBound.negative_transitions_checked ⟨113, by decide⟩)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs NegativeParts.Part02.row54.initial NegativeParts.Part02.row54.tail
      (NegativeParts.Part02.rows_checked _ (by decide +kernel))
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs NegativeParts.Part02.row55.initial NegativeParts.Part02.row55.tail
      (NegativeParts.Part02.rows_checked _ (by decide +kernel))
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs NegativeParts.Part02.row56.initial NegativeParts.Part02.row56.tail
      (NegativeParts.Part02.rows_checked _ (by decide +kernel))
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs NegativeParts.Part02.row57.initial NegativeParts.Part02.row57.tail
      (NegativeParts.Part02.rows_checked _ (by decide +kernel))
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs NegativeParts.Part02.row58.initial NegativeParts.Part02.row58.tail
      (NegativeParts.Part02.rows_checked _ (by decide +kernel))
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs NegativeParts.Part02.row59.initial NegativeParts.Part02.row59.tail
      (NegativeParts.Part02.rows_checked _ (by decide +kernel))
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs NegativeParts.Part02.row60.initial NegativeParts.Part02.row60.tail
      (NegativeParts.Part02.rows_checked _ (by decide +kernel))
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs NegativeParts.Part02.row61.initial NegativeParts.Part02.row61.tail
      (NegativeParts.Part02.rows_checked _ (by decide +kernel))
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs NegativeParts.Part02.row62.initial NegativeParts.Part02.row62.tail
      (NegativeParts.Part02.rows_checked _ (by decide +kernel))
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs NegativeParts.Part03.row63.initial NegativeParts.Part03.row63.tail
      (NegativeParts.Part03.rows_checked _ (by decide +kernel))
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs NegativeParts.Part03.row64.initial NegativeParts.Part03.row64.tail
      (NegativeParts.Part03.rows_checked _ (by decide +kernel))
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs NegativeParts.Part03.row65.initial NegativeParts.Part03.row65.tail
      (NegativeParts.Part03.rows_checked _ (by decide +kernel))
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs NegativeParts.Part03.row66.initial NegativeParts.Part03.row66.tail
      (NegativeParts.Part03.rows_checked _ (by decide +kernel))
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs NegativeParts.Part03.row67.initial NegativeParts.Part03.row67.tail
      (NegativeParts.Part03.rows_checked _ (by decide +kernel))
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs NegativeParts.Part03.row68.initial NegativeParts.Part03.row68.tail
      (NegativeParts.Part03.rows_checked _ (by decide +kernel))
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs NegativeParts.Part03.row69.initial NegativeParts.Part03.row69.tail
      (NegativeParts.Part03.rows_checked _ (by decide +kernel))
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs NegativeParts.Part03.row70.initial NegativeParts.Part03.row70.tail
      (NegativeParts.Part03.rows_checked _ (by decide +kernel))
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs NegativeParts.Part03.row71.initial NegativeParts.Part03.row71.tail
      (NegativeParts.Part03.rows_checked _ (by decide +kernel))
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs NegativeParts.Part03.row72.initial NegativeParts.Part03.row72.tail
      (NegativeParts.Part03.rows_checked _ (by decide +kernel))
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs NegativeParts.Part03.row73.initial NegativeParts.Part03.row73.tail
      (NegativeParts.Part03.rows_checked _ (by decide +kernel))
  cases hw

theorem negativeWord_rejected {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (i : Fin 74) :
    ¬ M.accepts (negativeWord i) :=
  all_negativeWords_rejected M hc hs _ (negativeWord_mem_checked i)

theorem final_negative_rejected {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) :
    ¬ M.accepts ⟨[13, 11], none⟩ := by
  exact negativeWord_rejected M hc hs ⟨73, by decide⟩

#print axioms negativeWord_mem_checked
#print axioms negativeWord_rejected
#print axioms final_negative_rejected
end Agent104.DFASafety.TwentyOneStateLowerBound
