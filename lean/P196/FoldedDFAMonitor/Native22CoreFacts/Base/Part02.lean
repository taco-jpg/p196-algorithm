import P196.FoldedDFAMonitor.Native22CoreFacts.Data
import P196.FoldedDFAMonitor.NativeContinuation.Core
import P196.FoldedDFAMonitor.NativeSamples.Negative010
import P196.FoldedDFAMonitor.NativeSamples.Negative011
import P196.FoldedDFAMonitor.NativeSamples.Negative012
import P196.FoldedDFAMonitor.NativeSamples.Negative013
import P196.FoldedDFAMonitor.NativeSamples.Negative019
import P196.FoldedDFAMonitor.NativeSamples.Negative021
import P196.FoldedDFAMonitor.NativeSamples.Negative022
import P196.FoldedDFAMonitor.NativeSamples.Negative026
import P196.FoldedDFAMonitor.NativeSamples.Negative036
import P196.FoldedDFAMonitor.NativeSamples.Negative037
import P196.FoldedDFAMonitor.NativeSamples.Negative065
import P196.FoldedDFAMonitor.TwentyOneStateLowerBound.NegativeParts.Part02
import P196.FoldedDFAMonitor.TwentyStateLowerBound.Checks

namespace Agent104.DFASafety.Native22CoreFacts.Base.Part02
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def words : List Word := [
  ⟨[1, 6], some 4⟩,
  ⟨[1, 6], some 10⟩,
  ⟨[1, 6], some 14⟩,
  ⟨[1, 6], some 16⟩,
  ⟨[1, 6], some 18⟩,
  ⟨[1, 6], none⟩,
  ⟨[1, 7, 10], none⟩,
  ⟨[1, 7, 11, 2], none⟩,
  ⟨[1, 7, 11, 7], none⟩,
  ⟨[1, 7, 11], some 0⟩,
  ⟨[1, 7, 11], some 4⟩,
  ⟨[1, 7, 11], some 10⟩,
  ⟨[1, 7, 11], some 14⟩,
  ⟨[1, 7, 11], none⟩,
  ⟨[1, 7, 14], some 16⟩,
  ⟨[1, 7, 14], none⟩,
  ⟨[1, 7, 15], some 18⟩,
  ⟨[1, 7, 1], none⟩,
  ⟨[1, 7, 2], none⟩,
  ⟨[1, 7, 3, 2], none⟩,
  ⟨[1, 7, 5], none⟩,
  ⟨[1, 7, 6], none⟩,
  ⟨[1, 7, 7], some 0⟩,
  ⟨[1, 7, 7], none⟩,
  ⟨[1, 7, 8, 7], none⟩,
  ⟨[1, 7, 9, 4], none⟩,
  ⟨[1, 7, 9], none⟩,
  ⟨[1, 7], some 0⟩,
  ⟨[1, 7], some 2⟩,
  ⟨[1, 7], some 4⟩,
  ⟨[1, 7], some 6⟩,
  ⟨[1, 7], some 8⟩,
  ⟨[1, 7], some 10⟩,
  ⟨[1, 7], some 12⟩,
  ⟨[1, 7], some 14⟩,
  ⟨[1, 7], some 16⟩,
  ⟨[1, 7], some 18⟩,
  ⟨[1, 7], none⟩,
  ⟨[1, 8, 14], some 14⟩,
  ⟨[1, 8], some 0⟩,
  ⟨[1, 8], some 10⟩,
  ⟨[1, 8], some 14⟩,
  ⟨[1, 8], some 16⟩,
  ⟨[1, 8], some 18⟩,
  ⟨[1, 8], none⟩,
  ⟨[1, 9, 10], some 4⟩,
  ⟨[1, 9, 8], none⟩,
  ⟨[1, 9], some 0⟩,
  ⟨[1, 9], some 10⟩,
  ⟨[1, 9], some 14⟩,
  ⟨[1, 9], some 16⟩,
  ⟨[1, 9], some 18⟩,
  ⟨[1, 9], none⟩,
  ⟨[10, 1, 11], none⟩,
  ⟨[10, 1, 2], some 0⟩,
  ⟨[10, 1, 4], some 4⟩,
  ⟨[10, 1, 7], none⟩,
  ⟨[10, 10], none⟩,
  ⟨[10, 13], some 0⟩,
  ⟨[10, 13], some 8⟩,
  ⟨[10, 13], some 16⟩,
  ⟨[10, 13], none⟩,
  ⟨[10, 14], some 14⟩,
  ⟨[10, 1], some 0⟩
]

theorem words_rejected {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) :
    ∀ w ∈ words, ¬ M.accepts w := by
  intro w hw
  change w ∈ [⟨[1, 6], some 4⟩, ⟨[1, 6], some 10⟩, ⟨[1, 6], some 14⟩, ⟨[1, 6], some 16⟩, ⟨[1, 6], some 18⟩, ⟨[1, 6], none⟩, ⟨[1, 7, 10], none⟩, ⟨[1, 7, 11, 2], none⟩, ⟨[1, 7, 11, 7], none⟩, ⟨[1, 7, 11], some 0⟩, ⟨[1, 7, 11], some 4⟩, ⟨[1, 7, 11], some 10⟩, ⟨[1, 7, 11], some 14⟩, ⟨[1, 7, 11], none⟩, ⟨[1, 7, 14], some 16⟩, ⟨[1, 7, 14], none⟩, ⟨[1, 7, 15], some 18⟩, ⟨[1, 7, 1], none⟩, ⟨[1, 7, 2], none⟩, ⟨[1, 7, 3, 2], none⟩, ⟨[1, 7, 5], none⟩, ⟨[1, 7, 6], none⟩, ⟨[1, 7, 7], some 0⟩, ⟨[1, 7, 7], none⟩, ⟨[1, 7, 8, 7], none⟩, ⟨[1, 7, 9, 4], none⟩, ⟨[1, 7, 9], none⟩, ⟨[1, 7], some 0⟩, ⟨[1, 7], some 2⟩, ⟨[1, 7], some 4⟩, ⟨[1, 7], some 6⟩, ⟨[1, 7], some 8⟩, ⟨[1, 7], some 10⟩, ⟨[1, 7], some 12⟩, ⟨[1, 7], some 14⟩, ⟨[1, 7], some 16⟩, ⟨[1, 7], some 18⟩, ⟨[1, 7], none⟩, ⟨[1, 8, 14], some 14⟩, ⟨[1, 8], some 0⟩, ⟨[1, 8], some 10⟩, ⟨[1, 8], some 14⟩, ⟨[1, 8], some 16⟩, ⟨[1, 8], some 18⟩, ⟨[1, 8], none⟩, ⟨[1, 9, 10], some 4⟩, ⟨[1, 9, 8], none⟩, ⟨[1, 9], some 0⟩, ⟨[1, 9], some 10⟩, ⟨[1, 9], some 14⟩, ⟨[1, 9], some 16⟩, ⟨[1, 9], some 18⟩, ⟨[1, 9], none⟩, ⟨[10, 1, 11], none⟩, ⟨[10, 1, 2], some 0⟩, ⟨[10, 1, 4], some 4⟩, ⟨[10, 1, 7], none⟩, ⟨[10, 10], none⟩, ⟨[10, 13], some 0⟩, ⟨[10, 13], some 8⟩, ⟨[10, 13], some 16⟩, ⟨[10, 13], none⟩, ⟨[10, 14], some 14⟩, ⟨[10, 1], some 0⟩] at hw
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative010.row05.initial Agent104.DFASafety.NativeSamples.Negative010.row05.tail Agent104.DFASafety.NativeSamples.Negative010.row05_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative010.row07.initial Agent104.DFASafety.NativeSamples.Negative010.row07.tail Agent104.DFASafety.NativeSamples.Negative010.row07_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative010.row09.initial Agent104.DFASafety.NativeSamples.Negative010.row09.tail Agent104.DFASafety.NativeSamples.Negative010.row09_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative010.row10.initial Agent104.DFASafety.NativeSamples.Negative010.row10.tail Agent104.DFASafety.NativeSamples.Negative010.row10_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative010.row11.initial Agent104.DFASafety.NativeSamples.Negative010.row11.tail Agent104.DFASafety.NativeSamples.Negative010.row11_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative010.row12.initial Agent104.DFASafety.NativeSamples.Negative010.row12.tail Agent104.DFASafety.NativeSamples.Negative010.row12_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative011.row03.initial Agent104.DFASafety.NativeSamples.Negative011.row03.tail Agent104.DFASafety.NativeSamples.Negative011.row03_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative011.row07.initial Agent104.DFASafety.NativeSamples.Negative011.row07.tail Agent104.DFASafety.NativeSamples.Negative011.row07_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative011.row09.initial Agent104.DFASafety.NativeSamples.Negative011.row09.tail Agent104.DFASafety.NativeSamples.Negative011.row09_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative011.row04.initial Agent104.DFASafety.NativeSamples.Negative011.row04.tail Agent104.DFASafety.NativeSamples.Negative011.row04_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part02.row56.initial Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part02.row56.tail Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part02.row56_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative011.row05.initial Agent104.DFASafety.NativeSamples.Negative011.row05.tail Agent104.DFASafety.NativeSamples.Negative011.row05_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative011.row06.initial Agent104.DFASafety.NativeSamples.Negative011.row06.tail Agent104.DFASafety.NativeSamples.Negative011.row06_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative019.row15.initial Agent104.DFASafety.NativeSamples.Negative019.row15.tail Agent104.DFASafety.NativeSamples.Negative019.row15_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative065.row06.initial Agent104.DFASafety.NativeSamples.Negative065.row06.tail Agent104.DFASafety.NativeSamples.Negative065.row06_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative010.row11.initial Agent104.DFASafety.NativeSamples.Negative010.row11.tail Agent104.DFASafety.NativeSamples.Negative010.row11_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative065.row05.initial Agent104.DFASafety.NativeSamples.Negative065.row05.tail Agent104.DFASafety.NativeSamples.Negative065.row05_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative011.row02.initial Agent104.DFASafety.NativeSamples.Negative011.row02.tail Agent104.DFASafety.NativeSamples.Negative011.row02_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative011.row10.initial Agent104.DFASafety.NativeSamples.Negative011.row10.tail Agent104.DFASafety.NativeSamples.Negative011.row10_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative011.row11.initial Agent104.DFASafety.NativeSamples.Negative011.row11.tail Agent104.DFASafety.NativeSamples.Negative011.row11_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative011.row12.initial Agent104.DFASafety.NativeSamples.Negative011.row12.tail Agent104.DFASafety.NativeSamples.Negative011.row12_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative011.row13.initial Agent104.DFASafety.NativeSamples.Negative011.row13.tail Agent104.DFASafety.NativeSamples.Negative011.row13_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative011.row14.initial Agent104.DFASafety.NativeSamples.Negative011.row14.tail Agent104.DFASafety.NativeSamples.Negative011.row14_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative011.row15.initial Agent104.DFASafety.NativeSamples.Negative011.row15.tail Agent104.DFASafety.NativeSamples.Negative011.row15_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      (Agent104.DFASafety.TwentyStateLowerBound.certificate.negative ⟨75, by decide⟩).initial (Agent104.DFASafety.TwentyStateLowerBound.certificate.negative ⟨75, by decide⟩).tail (Agent104.DFASafety.TwentyStateLowerBound.negative_transitions_checked ⟨75, by decide⟩) _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative036.row05.initial Agent104.DFASafety.NativeSamples.Negative036.row05.tail Agent104.DFASafety.NativeSamples.Negative036.row05_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative011.row16.initial Agent104.DFASafety.NativeSamples.Negative011.row16.tail Agent104.DFASafety.NativeSamples.Negative011.row16_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative010.row14.initial Agent104.DFASafety.NativeSamples.Negative010.row14.tail Agent104.DFASafety.NativeSamples.Negative010.row14_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative010.row15.initial Agent104.DFASafety.NativeSamples.Negative010.row15.tail Agent104.DFASafety.NativeSamples.Negative010.row15_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative010.row16.initial Agent104.DFASafety.NativeSamples.Negative010.row16.tail Agent104.DFASafety.NativeSamples.Negative010.row16_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative010.row17.initial Agent104.DFASafety.NativeSamples.Negative010.row17.tail Agent104.DFASafety.NativeSamples.Negative010.row17_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative010.row18.initial Agent104.DFASafety.NativeSamples.Negative010.row18.tail Agent104.DFASafety.NativeSamples.Negative010.row18_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative010.row19.initial Agent104.DFASafety.NativeSamples.Negative010.row19.tail Agent104.DFASafety.NativeSamples.Negative010.row19_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative010.row20.initial Agent104.DFASafety.NativeSamples.Negative010.row20.tail Agent104.DFASafety.NativeSamples.Negative010.row20_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative010.row21.initial Agent104.DFASafety.NativeSamples.Negative010.row21.tail Agent104.DFASafety.NativeSamples.Negative010.row21_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative010.row22.initial Agent104.DFASafety.NativeSamples.Negative010.row22.tail Agent104.DFASafety.NativeSamples.Negative010.row22_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative010.row23.initial Agent104.DFASafety.NativeSamples.Negative010.row23.tail Agent104.DFASafety.NativeSamples.Negative010.row23_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative011.row00.initial Agent104.DFASafety.NativeSamples.Negative011.row00.tail Agent104.DFASafety.NativeSamples.Negative011.row00_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative065.row12.initial Agent104.DFASafety.NativeSamples.Negative065.row12.tail Agent104.DFASafety.NativeSamples.Negative065.row12_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative011.row17.initial Agent104.DFASafety.NativeSamples.Negative011.row17.tail Agent104.DFASafety.NativeSamples.Negative011.row17_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative011.row21.initial Agent104.DFASafety.NativeSamples.Negative011.row21.tail Agent104.DFASafety.NativeSamples.Negative011.row21_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative011.row23.initial Agent104.DFASafety.NativeSamples.Negative011.row23.tail Agent104.DFASafety.NativeSamples.Negative011.row23_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative012.row00.initial Agent104.DFASafety.NativeSamples.Negative012.row00.tail Agent104.DFASafety.NativeSamples.Negative012.row00_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative012.row01.initial Agent104.DFASafety.NativeSamples.Negative012.row01.tail Agent104.DFASafety.NativeSamples.Negative012.row01_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative012.row02.initial Agent104.DFASafety.NativeSamples.Negative012.row02.tail Agent104.DFASafety.NativeSamples.Negative012.row02_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative065.row13.initial Agent104.DFASafety.NativeSamples.Negative065.row13.tail Agent104.DFASafety.NativeSamples.Negative065.row13_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative022.row06.initial Agent104.DFASafety.NativeSamples.Negative022.row06.tail Agent104.DFASafety.NativeSamples.Negative022.row06_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative012.row07.initial Agent104.DFASafety.NativeSamples.Negative012.row07.tail Agent104.DFASafety.NativeSamples.Negative012.row07_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative012.row09.initial Agent104.DFASafety.NativeSamples.Negative012.row09.tail Agent104.DFASafety.NativeSamples.Negative012.row09_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative012.row11.initial Agent104.DFASafety.NativeSamples.Negative012.row11.tail Agent104.DFASafety.NativeSamples.Negative012.row11_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative012.row12.initial Agent104.DFASafety.NativeSamples.Negative012.row12.tail Agent104.DFASafety.NativeSamples.Negative012.row12_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative012.row13.initial Agent104.DFASafety.NativeSamples.Negative012.row13.tail Agent104.DFASafety.NativeSamples.Negative012.row13_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative012.row14.initial Agent104.DFASafety.NativeSamples.Negative012.row14.tail Agent104.DFASafety.NativeSamples.Negative012.row14_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative037.row10.initial Agent104.DFASafety.NativeSamples.Negative037.row10.tail Agent104.DFASafety.NativeSamples.Negative037.row10_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative036.row15.initial Agent104.DFASafety.NativeSamples.Negative036.row15.tail Agent104.DFASafety.NativeSamples.Negative036.row15_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative036.row13.initial Agent104.DFASafety.NativeSamples.Negative036.row13.tail Agent104.DFASafety.NativeSamples.Negative036.row13_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative026.row04.initial Agent104.DFASafety.NativeSamples.Negative026.row04.tail Agent104.DFASafety.NativeSamples.Negative026.row04_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative013.row07.initial Agent104.DFASafety.NativeSamples.Negative013.row07.tail Agent104.DFASafety.NativeSamples.Negative013.row07_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative010.row08.initial Agent104.DFASafety.NativeSamples.Negative010.row08.tail Agent104.DFASafety.NativeSamples.Negative010.row08_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative022.row03.initial Agent104.DFASafety.NativeSamples.Negative022.row03.tail Agent104.DFASafety.NativeSamples.Negative022.row03_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative010.row09.initial Agent104.DFASafety.NativeSamples.Negative010.row09.tail Agent104.DFASafety.NativeSamples.Negative010.row09_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative013.row10.initial Agent104.DFASafety.NativeSamples.Negative013.row10.tail Agent104.DFASafety.NativeSamples.Negative013.row10_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative013.row11.initial Agent104.DFASafety.NativeSamples.Negative013.row11.tail Agent104.DFASafety.NativeSamples.Negative013.row11_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative021.row05.initial Agent104.DFASafety.NativeSamples.Negative021.row05.tail Agent104.DFASafety.NativeSamples.Negative021.row05_checked _ (by decide +kernel)
  cases hw

theorem word_index_mem : ∀ j : Fin 64, wordAt (128 + j.val) ∈ words := by
  decide +kernel

#print axioms words_rejected
#print axioms word_index_mem
end Agent104.DFASafety.Native22CoreFacts.Base.Part02
