import P196.FoldedDFAMonitor.Native22CoreFacts.Data
import P196.FoldedDFAMonitor.NativeContinuation.Core
import P196.FoldedDFAMonitor.NativeSamples.Negative008
import P196.FoldedDFAMonitor.NativeSamples.Negative016
import P196.FoldedDFAMonitor.NativeSamples.Negative017
import P196.FoldedDFAMonitor.NativeSamples.Negative023
import P196.FoldedDFAMonitor.NativeSamples.Negative025
import P196.FoldedDFAMonitor.NativeSamples.Negative026
import P196.FoldedDFAMonitor.NativeSamples.Negative033
import P196.FoldedDFAMonitor.NativeSamples.Negative035
import P196.FoldedDFAMonitor.NativeSamples.Negative036
import P196.FoldedDFAMonitor.NativeSamples.Negative038
import P196.FoldedDFAMonitor.NativeSamples.Negative039
import P196.FoldedDFAMonitor.NativeSamples.Negative040
import P196.FoldedDFAMonitor.NativeSamples.Negative062
import P196.FoldedDFAMonitor.NativeSamples.Negative064
import P196.FoldedDFAMonitor.NativeSamples.Negative065
import P196.FoldedDFAMonitor.NativeSamples.Negative066
import P196.FoldedDFAMonitor.NativeSamples.Negative067
import P196.FoldedDFAMonitor.TwentyOneStateLowerBound.NegativeParts.Part03
import P196.FoldedDFAMonitor.TwentyStateLowerBound.Checks

namespace Agent104.DFASafety.Native22CoreFacts.Base.Part13
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def words : List Word := [
  ⟨[8, 8, 3, 8], some 10⟩,
  ⟨[8, 9], some 0⟩,
  ⟨[8, 9], some 10⟩,
  ⟨[8, 9], some 16⟩,
  ⟨[8, 9], none⟩,
  ⟨[8], some 0⟩,
  ⟨[8], some 10⟩,
  ⟨[8], some 14⟩,
  ⟨[8], some 18⟩,
  ⟨[8], none⟩,
  ⟨[9, 10, 3], some 4⟩,
  ⟨[9, 10], some 0⟩,
  ⟨[9, 10], some 2⟩,
  ⟨[9, 10], some 10⟩,
  ⟨[9, 10], none⟩,
  ⟨[9, 11, 2], none⟩,
  ⟨[9, 11, 9], none⟩,
  ⟨[9, 13, 11], none⟩,
  ⟨[9, 13], some 0⟩,
  ⟨[9, 13], some 10⟩,
  ⟨[9, 13], some 18⟩,
  ⟨[9, 13], none⟩,
  ⟨[9, 14, 11], some 12⟩,
  ⟨[9, 14], some 0⟩,
  ⟨[9, 14], some 10⟩,
  ⟨[9, 14], some 18⟩,
  ⟨[9, 14], none⟩,
  ⟨[9, 16], some 2⟩,
  ⟨[9, 16], some 4⟩,
  ⟨[9, 16], some 6⟩,
  ⟨[9, 16], some 10⟩,
  ⟨[9, 16], some 14⟩,
  ⟨[9, 16], some 16⟩,
  ⟨[9, 16], none⟩,
  ⟨[9, 1], some 14⟩,
  ⟨[9, 1], some 18⟩,
  ⟨[9, 1], none⟩,
  ⟨[9, 2], some 0⟩,
  ⟨[9, 2], some 10⟩,
  ⟨[9, 2], some 18⟩,
  ⟨[9, 2], none⟩,
  ⟨[9, 3, 1], none⟩,
  ⟨[9, 3, 2], none⟩,
  ⟨[9, 3, 3, 2], none⟩,
  ⟨[9, 3], some 0⟩,
  ⟨[9, 3], some 2⟩,
  ⟨[9, 3], some 4⟩,
  ⟨[9, 3], some 6⟩,
  ⟨[9, 3], some 8⟩,
  ⟨[9, 3], some 14⟩,
  ⟨[9, 3], none⟩,
  ⟨[9, 4], some 0⟩,
  ⟨[9, 4], some 10⟩,
  ⟨[9, 4], some 18⟩,
  ⟨[9, 4], none⟩,
  ⟨[9, 5, 0], none⟩,
  ⟨[9, 5], some 0⟩,
  ⟨[9, 5], some 10⟩,
  ⟨[9, 5], some 14⟩,
  ⟨[9, 5], some 18⟩,
  ⟨[9, 5], none⟩,
  ⟨[9, 6], some 14⟩,
  ⟨[9, 6], some 18⟩,
  ⟨[9, 6], none⟩
]

theorem words_rejected {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) :
    ∀ w ∈ words, ¬ M.accepts w := by
  intro w hw
  change w ∈ [⟨[8, 8, 3, 8], some 10⟩, ⟨[8, 9], some 0⟩, ⟨[8, 9], some 10⟩, ⟨[8, 9], some 16⟩, ⟨[8, 9], none⟩, ⟨[8], some 0⟩, ⟨[8], some 10⟩, ⟨[8], some 14⟩, ⟨[8], some 18⟩, ⟨[8], none⟩, ⟨[9, 10, 3], some 4⟩, ⟨[9, 10], some 0⟩, ⟨[9, 10], some 2⟩, ⟨[9, 10], some 10⟩, ⟨[9, 10], none⟩, ⟨[9, 11, 2], none⟩, ⟨[9, 11, 9], none⟩, ⟨[9, 13, 11], none⟩, ⟨[9, 13], some 0⟩, ⟨[9, 13], some 10⟩, ⟨[9, 13], some 18⟩, ⟨[9, 13], none⟩, ⟨[9, 14, 11], some 12⟩, ⟨[9, 14], some 0⟩, ⟨[9, 14], some 10⟩, ⟨[9, 14], some 18⟩, ⟨[9, 14], none⟩, ⟨[9, 16], some 2⟩, ⟨[9, 16], some 4⟩, ⟨[9, 16], some 6⟩, ⟨[9, 16], some 10⟩, ⟨[9, 16], some 14⟩, ⟨[9, 16], some 16⟩, ⟨[9, 16], none⟩, ⟨[9, 1], some 14⟩, ⟨[9, 1], some 18⟩, ⟨[9, 1], none⟩, ⟨[9, 2], some 0⟩, ⟨[9, 2], some 10⟩, ⟨[9, 2], some 18⟩, ⟨[9, 2], none⟩, ⟨[9, 3, 1], none⟩, ⟨[9, 3, 2], none⟩, ⟨[9, 3, 3, 2], none⟩, ⟨[9, 3], some 0⟩, ⟨[9, 3], some 2⟩, ⟨[9, 3], some 4⟩, ⟨[9, 3], some 6⟩, ⟨[9, 3], some 8⟩, ⟨[9, 3], some 14⟩, ⟨[9, 3], none⟩, ⟨[9, 4], some 0⟩, ⟨[9, 4], some 10⟩, ⟨[9, 4], some 18⟩, ⟨[9, 4], none⟩, ⟨[9, 5, 0], none⟩, ⟨[9, 5], some 0⟩, ⟨[9, 5], some 10⟩, ⟨[9, 5], some 14⟩, ⟨[9, 5], some 18⟩, ⟨[9, 5], none⟩, ⟨[9, 6], some 14⟩, ⟨[9, 6], some 18⟩, ⟨[9, 6], none⟩] at hw
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative062.row00.initial Agent104.DFASafety.NativeSamples.Negative062.row00.tail Agent104.DFASafety.NativeSamples.Negative062.row00_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative064.row00.initial Agent104.DFASafety.NativeSamples.Negative064.row00.tail Agent104.DFASafety.NativeSamples.Negative064.row00_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative064.row01.initial Agent104.DFASafety.NativeSamples.Negative064.row01.tail Agent104.DFASafety.NativeSamples.Negative064.row01_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative040.row09.initial Agent104.DFASafety.NativeSamples.Negative040.row09.tail Agent104.DFASafety.NativeSamples.Negative040.row09_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative064.row02.initial Agent104.DFASafety.NativeSamples.Negative064.row02.tail Agent104.DFASafety.NativeSamples.Negative064.row02_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative064.row03.initial Agent104.DFASafety.NativeSamples.Negative064.row03.tail Agent104.DFASafety.NativeSamples.Negative064.row03_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative064.row08.initial Agent104.DFASafety.NativeSamples.Negative064.row08.tail Agent104.DFASafety.NativeSamples.Negative064.row08_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative064.row10.initial Agent104.DFASafety.NativeSamples.Negative064.row10.tail Agent104.DFASafety.NativeSamples.Negative064.row10_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative064.row11.initial Agent104.DFASafety.NativeSamples.Negative064.row11.tail Agent104.DFASafety.NativeSamples.Negative064.row11_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative064.row12.initial Agent104.DFASafety.NativeSamples.Negative064.row12.tail Agent104.DFASafety.NativeSamples.Negative064.row12_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative033.row04.initial Agent104.DFASafety.NativeSamples.Negative033.row04.tail Agent104.DFASafety.NativeSamples.Negative033.row04_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative064.row19.initial Agent104.DFASafety.NativeSamples.Negative064.row19.tail Agent104.DFASafety.NativeSamples.Negative064.row19_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative016.row19.initial Agent104.DFASafety.NativeSamples.Negative016.row19.tail Agent104.DFASafety.NativeSamples.Negative016.row19_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative008.row04.initial Agent104.DFASafety.NativeSamples.Negative008.row04.tail Agent104.DFASafety.NativeSamples.Negative008.row04_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative064.row20.initial Agent104.DFASafety.NativeSamples.Negative064.row20.tail Agent104.DFASafety.NativeSamples.Negative064.row20_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative036.row13.initial Agent104.DFASafety.NativeSamples.Negative036.row13.tail Agent104.DFASafety.NativeSamples.Negative036.row13_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative036.row15.initial Agent104.DFASafety.NativeSamples.Negative036.row15.tail Agent104.DFASafety.NativeSamples.Negative036.row15_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative025.row13.initial Agent104.DFASafety.NativeSamples.Negative025.row13.tail Agent104.DFASafety.NativeSamples.Negative025.row13_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative065.row01.initial Agent104.DFASafety.NativeSamples.Negative065.row01.tail Agent104.DFASafety.NativeSamples.Negative065.row01_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative038.row02.initial Agent104.DFASafety.NativeSamples.Negative038.row02.tail Agent104.DFASafety.NativeSamples.Negative038.row02_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative038.row03.initial Agent104.DFASafety.NativeSamples.Negative038.row03.tail Agent104.DFASafety.NativeSamples.Negative038.row03_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative065.row02.initial Agent104.DFASafety.NativeSamples.Negative065.row02.tail Agent104.DFASafety.NativeSamples.Negative065.row02_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative017.row19.initial Agent104.DFASafety.NativeSamples.Negative017.row19.tail Agent104.DFASafety.NativeSamples.Negative017.row19_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative065.row03.initial Agent104.DFASafety.NativeSamples.Negative065.row03.tail Agent104.DFASafety.NativeSamples.Negative065.row03_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative023.row17.initial Agent104.DFASafety.NativeSamples.Negative023.row17.tail Agent104.DFASafety.NativeSamples.Negative023.row17_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative026.row11.initial Agent104.DFASafety.NativeSamples.Negative026.row11.tail Agent104.DFASafety.NativeSamples.Negative026.row11_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      (Agent104.DFASafety.TwentyStateLowerBound.certificate.negative ⟨105, by decide⟩).initial (Agent104.DFASafety.TwentyStateLowerBound.certificate.negative ⟨105, by decide⟩).tail (Agent104.DFASafety.TwentyStateLowerBound.negative_transitions_checked ⟨105, by decide⟩) _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative065.row05.initial Agent104.DFASafety.NativeSamples.Negative065.row05.tail Agent104.DFASafety.NativeSamples.Negative065.row05_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part03.row70.initial Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part03.row70.tail Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part03.row70_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative039.row00.initial Agent104.DFASafety.NativeSamples.Negative039.row00.tail Agent104.DFASafety.NativeSamples.Negative039.row00_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative065.row06.initial Agent104.DFASafety.NativeSamples.Negative065.row06.tail Agent104.DFASafety.NativeSamples.Negative065.row06_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative065.row07.initial Agent104.DFASafety.NativeSamples.Negative065.row07.tail Agent104.DFASafety.NativeSamples.Negative065.row07_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative065.row08.initial Agent104.DFASafety.NativeSamples.Negative065.row08.tail Agent104.DFASafety.NativeSamples.Negative065.row08_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative065.row09.initial Agent104.DFASafety.NativeSamples.Negative065.row09.tail Agent104.DFASafety.NativeSamples.Negative065.row09_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative035.row19.initial Agent104.DFASafety.NativeSamples.Negative035.row19.tail Agent104.DFASafety.NativeSamples.Negative035.row19_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative035.row20.initial Agent104.DFASafety.NativeSamples.Negative035.row20.tail Agent104.DFASafety.NativeSamples.Negative035.row20_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative064.row17.initial Agent104.DFASafety.NativeSamples.Negative064.row17.tail Agent104.DFASafety.NativeSamples.Negative064.row17_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative066.row02.initial Agent104.DFASafety.NativeSamples.Negative066.row02.tail Agent104.DFASafety.NativeSamples.Negative066.row02_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative066.row06.initial Agent104.DFASafety.NativeSamples.Negative066.row06.tail Agent104.DFASafety.NativeSamples.Negative066.row06_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative036.row01.initial Agent104.DFASafety.NativeSamples.Negative036.row01.tail Agent104.DFASafety.NativeSamples.Negative036.row01_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative066.row07.initial Agent104.DFASafety.NativeSamples.Negative066.row07.tail Agent104.DFASafety.NativeSamples.Negative066.row07_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative066.row16.initial Agent104.DFASafety.NativeSamples.Negative066.row16.tail Agent104.DFASafety.NativeSamples.Negative066.row16_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative066.row17.initial Agent104.DFASafety.NativeSamples.Negative066.row17.tail Agent104.DFASafety.NativeSamples.Negative066.row17_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative066.row18.initial Agent104.DFASafety.NativeSamples.Negative066.row18.tail Agent104.DFASafety.NativeSamples.Negative066.row18_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative066.row09.initial Agent104.DFASafety.NativeSamples.Negative066.row09.tail Agent104.DFASafety.NativeSamples.Negative066.row09_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative066.row10.initial Agent104.DFASafety.NativeSamples.Negative066.row10.tail Agent104.DFASafety.NativeSamples.Negative066.row10_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative066.row11.initial Agent104.DFASafety.NativeSamples.Negative066.row11.tail Agent104.DFASafety.NativeSamples.Negative066.row11_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative066.row12.initial Agent104.DFASafety.NativeSamples.Negative066.row12.tail Agent104.DFASafety.NativeSamples.Negative066.row12_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative066.row13.initial Agent104.DFASafety.NativeSamples.Negative066.row13.tail Agent104.DFASafety.NativeSamples.Negative066.row13_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative036.row04.initial Agent104.DFASafety.NativeSamples.Negative036.row04.tail Agent104.DFASafety.NativeSamples.Negative036.row04_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative066.row15.initial Agent104.DFASafety.NativeSamples.Negative066.row15.tail Agent104.DFASafety.NativeSamples.Negative066.row15_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative066.row21.initial Agent104.DFASafety.NativeSamples.Negative066.row21.tail Agent104.DFASafety.NativeSamples.Negative066.row21_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative066.row23.initial Agent104.DFASafety.NativeSamples.Negative066.row23.tail Agent104.DFASafety.NativeSamples.Negative066.row23_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative036.row10.initial Agent104.DFASafety.NativeSamples.Negative036.row10.tail Agent104.DFASafety.NativeSamples.Negative036.row10_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative067.row00.initial Agent104.DFASafety.NativeSamples.Negative067.row00.tail Agent104.DFASafety.NativeSamples.Negative067.row00_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative067.row08.initial Agent104.DFASafety.NativeSamples.Negative067.row08.tail Agent104.DFASafety.NativeSamples.Negative067.row08_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative067.row03.initial Agent104.DFASafety.NativeSamples.Negative067.row03.tail Agent104.DFASafety.NativeSamples.Negative067.row03_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative067.row06.initial Agent104.DFASafety.NativeSamples.Negative067.row06.tail Agent104.DFASafety.NativeSamples.Negative067.row06_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative036.row14.initial Agent104.DFASafety.NativeSamples.Negative036.row14.tail Agent104.DFASafety.NativeSamples.Negative036.row14_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative036.row15.initial Agent104.DFASafety.NativeSamples.Negative036.row15.tail Agent104.DFASafety.NativeSamples.Negative036.row15_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative067.row07.initial Agent104.DFASafety.NativeSamples.Negative067.row07.tail Agent104.DFASafety.NativeSamples.Negative067.row07_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative036.row19.initial Agent104.DFASafety.NativeSamples.Negative036.row19.tail Agent104.DFASafety.NativeSamples.Negative036.row19_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative025.row13.initial Agent104.DFASafety.NativeSamples.Negative025.row13.tail Agent104.DFASafety.NativeSamples.Negative025.row13_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative067.row10.initial Agent104.DFASafety.NativeSamples.Negative067.row10.tail Agent104.DFASafety.NativeSamples.Negative067.row10_checked
  cases hw

theorem word_index_mem : ∀ j : Fin 64, wordAt (832 + j.val) ∈ words := by
  decide +kernel

#print axioms words_rejected
#print axioms word_index_mem
end Agent104.DFASafety.Native22CoreFacts.Base.Part13
