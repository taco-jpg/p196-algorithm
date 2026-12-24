import P196.FoldedDFAMonitor.Native22CoreFacts.Data
import P196.FoldedDFAMonitor.NativeContinuation.Core
import P196.FoldedDFAMonitor.NativeSamples.Negative004
import P196.FoldedDFAMonitor.NativeSamples.Negative009
import P196.FoldedDFAMonitor.NativeSamples.Negative013
import P196.FoldedDFAMonitor.NativeSamples.Negative014
import P196.FoldedDFAMonitor.NativeSamples.Negative015
import P196.FoldedDFAMonitor.NativeSamples.Negative019
import P196.FoldedDFAMonitor.NativeSamples.Negative021
import P196.FoldedDFAMonitor.NativeSamples.Negative026
import P196.FoldedDFAMonitor.NativeSamples.Negative033
import P196.FoldedDFAMonitor.NativeSamples.Negative036
import P196.FoldedDFAMonitor.NativeSamples.Negative043
import P196.FoldedDFAMonitor.NativeSamples.Negative044
import P196.FoldedDFAMonitor.NativeSamples.Negative045
import P196.FoldedDFAMonitor.NativeSamples.Negative046
import P196.FoldedDFAMonitor.NativeSamples.Negative052
import P196.FoldedDFAMonitor.NativeSamples.Negative053
import P196.FoldedDFAMonitor.TwentyOneStateLowerBound.NegativeParts.Part02
import P196.FoldedDFAMonitor.TwentyStateLowerBound.Checks

namespace Agent104.DFASafety.Native22CoreFacts.Base.Part03
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def words : List Word := [
  ⟨[10, 1], some 12⟩,
  ⟨[10, 1], some 16⟩,
  ⟨[10, 2], none⟩,
  ⟨[10, 3, 2], none⟩,
  ⟨[10, 3], some 0⟩,
  ⟨[10, 3], some 10⟩,
  ⟨[10, 3], some 12⟩,
  ⟨[10, 3], some 16⟩,
  ⟨[10, 4, 11], some 14⟩,
  ⟨[10, 4, 8], some 6⟩,
  ⟨[10, 4], some 10⟩,
  ⟨[10, 4], none⟩,
  ⟨[10, 5, 11], none⟩,
  ⟨[10, 5], some 0⟩,
  ⟨[10, 5], some 8⟩,
  ⟨[10, 5], some 12⟩,
  ⟨[10, 5], some 16⟩,
  ⟨[10, 6, 1, 7, 11, 10], none⟩,
  ⟨[10, 6, 10], none⟩,
  ⟨[10, 6, 11, 10], none⟩,
  ⟨[10, 6, 11], some 14⟩,
  ⟨[10, 6, 14], some 10⟩,
  ⟨[10, 6, 2], none⟩,
  ⟨[10, 6, 3, 2], none⟩,
  ⟨[10, 6, 3], some 10⟩,
  ⟨[10, 6, 7], some 0⟩,
  ⟨[10, 6], some 0⟩,
  ⟨[10, 6], some 4⟩,
  ⟨[10, 6], some 10⟩,
  ⟨[10, 6], some 14⟩,
  ⟨[10, 6], none⟩,
  ⟨[10, 7, 11, 10], none⟩,
  ⟨[10, 7], some 0⟩,
  ⟨[10, 7], some 8⟩,
  ⟨[10, 7], some 16⟩,
  ⟨[10, 7], none⟩,
  ⟨[10, 8], some 18⟩,
  ⟨[10, 8], none⟩,
  ⟨[10, 9], some 0⟩,
  ⟨[10], some 0⟩,
  ⟨[10], some 2⟩,
  ⟨[10], some 4⟩,
  ⟨[10], some 6⟩,
  ⟨[10], some 8⟩,
  ⟨[10], some 10⟩,
  ⟨[10], some 12⟩,
  ⟨[10], some 14⟩,
  ⟨[10], some 16⟩,
  ⟨[10], some 18⟩,
  ⟨[10], none⟩,
  ⟨[12, 15], some 16⟩,
  ⟨[12, 7], some 0⟩,
  ⟨[12, 7], some 16⟩,
  ⟨[12], some 0⟩,
  ⟨[12], some 4⟩,
  ⟨[12], some 8⟩,
  ⟨[12], some 10⟩,
  ⟨[12], some 14⟩,
  ⟨[12], some 16⟩,
  ⟨[12], some 18⟩,
  ⟨[12], none⟩,
  ⟨[13, 10], some 10⟩,
  ⟨[13, 10], some 18⟩,
  ⟨[13, 10], none⟩
]

theorem words_rejected {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) :
    ∀ w ∈ words, ¬ M.accepts w := by
  intro w hw
  change w ∈ [⟨[10, 1], some 12⟩, ⟨[10, 1], some 16⟩, ⟨[10, 2], none⟩, ⟨[10, 3, 2], none⟩, ⟨[10, 3], some 0⟩, ⟨[10, 3], some 10⟩, ⟨[10, 3], some 12⟩, ⟨[10, 3], some 16⟩, ⟨[10, 4, 11], some 14⟩, ⟨[10, 4, 8], some 6⟩, ⟨[10, 4], some 10⟩, ⟨[10, 4], none⟩, ⟨[10, 5, 11], none⟩, ⟨[10, 5], some 0⟩, ⟨[10, 5], some 8⟩, ⟨[10, 5], some 12⟩, ⟨[10, 5], some 16⟩, ⟨[10, 6, 1, 7, 11, 10], none⟩, ⟨[10, 6, 10], none⟩, ⟨[10, 6, 11, 10], none⟩, ⟨[10, 6, 11], some 14⟩, ⟨[10, 6, 14], some 10⟩, ⟨[10, 6, 2], none⟩, ⟨[10, 6, 3, 2], none⟩, ⟨[10, 6, 3], some 10⟩, ⟨[10, 6, 7], some 0⟩, ⟨[10, 6], some 0⟩, ⟨[10, 6], some 4⟩, ⟨[10, 6], some 10⟩, ⟨[10, 6], some 14⟩, ⟨[10, 6], none⟩, ⟨[10, 7, 11, 10], none⟩, ⟨[10, 7], some 0⟩, ⟨[10, 7], some 8⟩, ⟨[10, 7], some 16⟩, ⟨[10, 7], none⟩, ⟨[10, 8], some 18⟩, ⟨[10, 8], none⟩, ⟨[10, 9], some 0⟩, ⟨[10], some 0⟩, ⟨[10], some 2⟩, ⟨[10], some 4⟩, ⟨[10], some 6⟩, ⟨[10], some 8⟩, ⟨[10], some 10⟩, ⟨[10], some 12⟩, ⟨[10], some 14⟩, ⟨[10], some 16⟩, ⟨[10], some 18⟩, ⟨[10], none⟩, ⟨[12, 15], some 16⟩, ⟨[12, 7], some 0⟩, ⟨[12, 7], some 16⟩, ⟨[12], some 0⟩, ⟨[12], some 4⟩, ⟨[12], some 8⟩, ⟨[12], some 10⟩, ⟨[12], some 14⟩, ⟨[12], some 16⟩, ⟨[12], some 18⟩, ⟨[12], none⟩, ⟨[13, 10], some 10⟩, ⟨[13, 10], some 18⟩, ⟨[13, 10], none⟩] at hw
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative043.row20.initial Agent104.DFASafety.NativeSamples.Negative043.row20.tail Agent104.DFASafety.NativeSamples.Negative043.row20_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative021.row07.initial Agent104.DFASafety.NativeSamples.Negative021.row07.tail Agent104.DFASafety.NativeSamples.Negative021.row07_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative013.row13.initial Agent104.DFASafety.NativeSamples.Negative013.row13.tail Agent104.DFASafety.NativeSamples.Negative013.row13_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative013.row15.initial Agent104.DFASafety.NativeSamples.Negative013.row15.tail Agent104.DFASafety.NativeSamples.Negative013.row15_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative021.row09.initial Agent104.DFASafety.NativeSamples.Negative021.row09.tail Agent104.DFASafety.NativeSamples.Negative021.row09_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative013.row14.initial Agent104.DFASafety.NativeSamples.Negative013.row14.tail Agent104.DFASafety.NativeSamples.Negative013.row14_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative044.row06.initial Agent104.DFASafety.NativeSamples.Negative044.row06.tail Agent104.DFASafety.NativeSamples.Negative044.row06_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative021.row11.initial Agent104.DFASafety.NativeSamples.Negative021.row11.tail Agent104.DFASafety.NativeSamples.Negative021.row11_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative013.row16.initial Agent104.DFASafety.NativeSamples.Negative013.row16.tail Agent104.DFASafety.NativeSamples.Negative013.row16_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative036.row01.initial Agent104.DFASafety.NativeSamples.Negative036.row01.tail Agent104.DFASafety.NativeSamples.Negative036.row01_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      (Agent104.DFASafety.TwentyStateLowerBound.certificate.negative ⟨105, by decide⟩).initial (Agent104.DFASafety.TwentyStateLowerBound.certificate.negative ⟨105, by decide⟩).tail (Agent104.DFASafety.TwentyStateLowerBound.negative_transitions_checked ⟨105, by decide⟩) _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      (Agent104.DFASafety.TwentyStateLowerBound.certificate.negative ⟨138, by decide⟩).initial (Agent104.DFASafety.TwentyStateLowerBound.certificate.negative ⟨138, by decide⟩).tail (Agent104.DFASafety.TwentyStateLowerBound.negative_transitions_checked ⟨138, by decide⟩) _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative026.row13.initial Agent104.DFASafety.NativeSamples.Negative026.row13.tail Agent104.DFASafety.NativeSamples.Negative026.row13_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative045.row20.initial Agent104.DFASafety.NativeSamples.Negative045.row20.tail Agent104.DFASafety.NativeSamples.Negative045.row20_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative021.row15.initial Agent104.DFASafety.NativeSamples.Negative021.row15.tail Agent104.DFASafety.NativeSamples.Negative021.row15_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative019.row10.initial Agent104.DFASafety.NativeSamples.Negative019.row10.tail Agent104.DFASafety.NativeSamples.Negative019.row10_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative009.row16.initial Agent104.DFASafety.NativeSamples.Negative009.row16.tail Agent104.DFASafety.NativeSamples.Negative009.row16_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative013.row21.initial Agent104.DFASafety.NativeSamples.Negative013.row21.tail Agent104.DFASafety.NativeSamples.Negative013.row21_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative013.row22.initial Agent104.DFASafety.NativeSamples.Negative013.row22.tail Agent104.DFASafety.NativeSamples.Negative013.row22_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative014.row00.initial Agent104.DFASafety.NativeSamples.Negative014.row00.tail Agent104.DFASafety.NativeSamples.Negative014.row00_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative013.row23.initial Agent104.DFASafety.NativeSamples.Negative013.row23.tail Agent104.DFASafety.NativeSamples.Negative013.row23_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative014.row01.initial Agent104.DFASafety.NativeSamples.Negative014.row01.tail Agent104.DFASafety.NativeSamples.Negative014.row01_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative014.row02.initial Agent104.DFASafety.NativeSamples.Negative014.row02.tail Agent104.DFASafety.NativeSamples.Negative014.row02_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative014.row04.initial Agent104.DFASafety.NativeSamples.Negative014.row04.tail Agent104.DFASafety.NativeSamples.Negative014.row04_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative014.row03.initial Agent104.DFASafety.NativeSamples.Negative014.row03.tail Agent104.DFASafety.NativeSamples.Negative014.row03_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative014.row05.initial Agent104.DFASafety.NativeSamples.Negative014.row05.tail Agent104.DFASafety.NativeSamples.Negative014.row05_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative013.row17.initial Agent104.DFASafety.NativeSamples.Negative013.row17.tail Agent104.DFASafety.NativeSamples.Negative013.row17_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part02.row58.initial Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part02.row58.tail Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part02.row58_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative013.row18.initial Agent104.DFASafety.NativeSamples.Negative013.row18.tail Agent104.DFASafety.NativeSamples.Negative013.row18_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative013.row19.initial Agent104.DFASafety.NativeSamples.Negative013.row19.tail Agent104.DFASafety.NativeSamples.Negative013.row19_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative013.row20.initial Agent104.DFASafety.NativeSamples.Negative013.row20.tail Agent104.DFASafety.NativeSamples.Negative013.row20_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative014.row08.initial Agent104.DFASafety.NativeSamples.Negative014.row08.tail Agent104.DFASafety.NativeSamples.Negative014.row08_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative014.row06.initial Agent104.DFASafety.NativeSamples.Negative014.row06.tail Agent104.DFASafety.NativeSamples.Negative014.row06_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative009.row18.initial Agent104.DFASafety.NativeSamples.Negative009.row18.tail Agent104.DFASafety.NativeSamples.Negative009.row18_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative019.row11.initial Agent104.DFASafety.NativeSamples.Negative019.row11.tail Agent104.DFASafety.NativeSamples.Negative019.row11_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative014.row07.initial Agent104.DFASafety.NativeSamples.Negative014.row07.tail Agent104.DFASafety.NativeSamples.Negative014.row07_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative019.row16.initial Agent104.DFASafety.NativeSamples.Negative019.row16.tail Agent104.DFASafety.NativeSamples.Negative019.row16_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      (Agent104.DFASafety.TwentyStateLowerBound.certificate.negative ⟨108, by decide⟩).initial (Agent104.DFASafety.TwentyStateLowerBound.certificate.negative ⟨108, by decide⟩).tail (Agent104.DFASafety.TwentyStateLowerBound.negative_transitions_checked ⟨108, by decide⟩) _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative046.row12.initial Agent104.DFASafety.NativeSamples.Negative046.row12.tail Agent104.DFASafety.NativeSamples.Negative046.row12_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative014.row09.initial Agent104.DFASafety.NativeSamples.Negative014.row09.tail Agent104.DFASafety.NativeSamples.Negative014.row09_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative014.row10.initial Agent104.DFASafety.NativeSamples.Negative014.row10.tail Agent104.DFASafety.NativeSamples.Negative014.row10_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative014.row11.initial Agent104.DFASafety.NativeSamples.Negative014.row11.tail Agent104.DFASafety.NativeSamples.Negative014.row11_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative014.row12.initial Agent104.DFASafety.NativeSamples.Negative014.row12.tail Agent104.DFASafety.NativeSamples.Negative014.row12_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative014.row13.initial Agent104.DFASafety.NativeSamples.Negative014.row13.tail Agent104.DFASafety.NativeSamples.Negative014.row13_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative014.row14.initial Agent104.DFASafety.NativeSamples.Negative014.row14.tail Agent104.DFASafety.NativeSamples.Negative014.row14_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative014.row15.initial Agent104.DFASafety.NativeSamples.Negative014.row15.tail Agent104.DFASafety.NativeSamples.Negative014.row15_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative014.row16.initial Agent104.DFASafety.NativeSamples.Negative014.row16.tail Agent104.DFASafety.NativeSamples.Negative014.row16_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative014.row17.initial Agent104.DFASafety.NativeSamples.Negative014.row17.tail Agent104.DFASafety.NativeSamples.Negative014.row17_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative014.row18.initial Agent104.DFASafety.NativeSamples.Negative014.row18.tail Agent104.DFASafety.NativeSamples.Negative014.row18_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative014.row19.initial Agent104.DFASafety.NativeSamples.Negative014.row19.tail Agent104.DFASafety.NativeSamples.Negative014.row19_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative053.row14.initial Agent104.DFASafety.NativeSamples.Negative053.row14.tail Agent104.DFASafety.NativeSamples.Negative053.row14_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative052.row07.initial Agent104.DFASafety.NativeSamples.Negative052.row07.tail Agent104.DFASafety.NativeSamples.Negative052.row07_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative052.row09.initial Agent104.DFASafety.NativeSamples.Negative052.row09.tail Agent104.DFASafety.NativeSamples.Negative052.row09_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative015.row13.initial Agent104.DFASafety.NativeSamples.Negative015.row13.tail Agent104.DFASafety.NativeSamples.Negative015.row13_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative015.row15.initial Agent104.DFASafety.NativeSamples.Negative015.row15.tail Agent104.DFASafety.NativeSamples.Negative015.row15_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative015.row17.initial Agent104.DFASafety.NativeSamples.Negative015.row17.tail Agent104.DFASafety.NativeSamples.Negative015.row17_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative015.row18.initial Agent104.DFASafety.NativeSamples.Negative015.row18.tail Agent104.DFASafety.NativeSamples.Negative015.row18_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative015.row20.initial Agent104.DFASafety.NativeSamples.Negative015.row20.tail Agent104.DFASafety.NativeSamples.Negative015.row20_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative015.row21.initial Agent104.DFASafety.NativeSamples.Negative015.row21.tail Agent104.DFASafety.NativeSamples.Negative015.row21_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative015.row22.initial Agent104.DFASafety.NativeSamples.Negative015.row22.tail Agent104.DFASafety.NativeSamples.Negative015.row22_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative015.row23.initial Agent104.DFASafety.NativeSamples.Negative015.row23.tail Agent104.DFASafety.NativeSamples.Negative015.row23_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative033.row11.initial Agent104.DFASafety.NativeSamples.Negative033.row11.tail Agent104.DFASafety.NativeSamples.Negative033.row11_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative004.row01.initial Agent104.DFASafety.NativeSamples.Negative004.row01.tail Agent104.DFASafety.NativeSamples.Negative004.row01_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part02.row40.initial Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part02.row40.tail Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part02.row40_checked
  cases hw

theorem word_index_mem : ∀ j : Fin 64, wordAt (192 + j.val) ∈ words := by
  decide +kernel

#print axioms words_rejected
#print axioms word_index_mem
end Agent104.DFASafety.Native22CoreFacts.Base.Part03
