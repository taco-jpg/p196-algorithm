import P196.FoldedDFAMonitor.Native22CoreFacts.Data
import P196.FoldedDFAMonitor.NativeContinuation.Core
import P196.FoldedDFAMonitor.NativeSamples.Negative011
import P196.FoldedDFAMonitor.NativeSamples.Negative012
import P196.FoldedDFAMonitor.NativeSamples.Negative017
import P196.FoldedDFAMonitor.NativeSamples.Negative019
import P196.FoldedDFAMonitor.NativeSamples.Negative021
import P196.FoldedDFAMonitor.NativeSamples.Negative023
import P196.FoldedDFAMonitor.NativeSamples.Negative030
import P196.FoldedDFAMonitor.NativeSamples.Negative041
import P196.FoldedDFAMonitor.NativeSamples.Negative042
import P196.FoldedDFAMonitor.NativeSamples.Negative043
import P196.FoldedDFAMonitor.NativeSamples.Negative044
import P196.FoldedDFAMonitor.NativeSamples.Negative045
import P196.FoldedDFAMonitor.NativeSamples.Negative050
import P196.FoldedDFAMonitor.NativeSamples.Negative051
import P196.FoldedDFAMonitor.NativeSamples.Negative059
import P196.FoldedDFAMonitor.TwentyStateLowerBound.Checks

namespace Agent104.DFASafety.Native22CoreFacts.Base.Part09
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def words : List Word := [
  ⟨[4, 7], some 0⟩,
  ⟨[4, 7], some 8⟩,
  ⟨[4, 7], some 10⟩,
  ⟨[4, 7], some 14⟩,
  ⟨[4, 7], some 16⟩,
  ⟨[4, 7], some 18⟩,
  ⟨[4, 7], none⟩,
  ⟨[4, 8, 13], none⟩,
  ⟨[4, 8, 4], none⟩,
  ⟨[4, 8, 5], none⟩,
  ⟨[4, 8, 8], none⟩,
  ⟨[4, 8], some 8⟩,
  ⟨[4, 8], none⟩,
  ⟨[4, 9, 10], none⟩,
  ⟨[4, 9, 6, 3], some 4⟩,
  ⟨[4, 9, 8], some 6⟩,
  ⟨[4, 9], some 0⟩,
  ⟨[4, 9], some 10⟩,
  ⟨[4, 9], some 14⟩,
  ⟨[4, 9], some 16⟩,
  ⟨[4, 9], some 18⟩,
  ⟨[4, 9], none⟩,
  ⟨[4], some 0⟩,
  ⟨[4], some 2⟩,
  ⟨[4], some 4⟩,
  ⟨[4], some 6⟩,
  ⟨[4], some 8⟩,
  ⟨[4], some 10⟩,
  ⟨[4], some 12⟩,
  ⟨[4], some 14⟩,
  ⟨[4], some 16⟩,
  ⟨[4], some 18⟩,
  ⟨[4], none⟩,
  ⟨[5, 0], some 10⟩,
  ⟨[5, 0], some 14⟩,
  ⟨[5, 0], some 16⟩,
  ⟨[5, 0], some 18⟩,
  ⟨[5, 0], none⟩,
  ⟨[5, 10, 7], some 0⟩,
  ⟨[5, 10, 7], none⟩,
  ⟨[5, 10], some 0⟩,
  ⟨[5, 10], some 10⟩,
  ⟨[5, 10], some 14⟩,
  ⟨[5, 10], some 18⟩,
  ⟨[5, 10], none⟩,
  ⟨[5, 11, 10], none⟩,
  ⟨[5, 11, 14], none⟩,
  ⟨[5, 11], some 2⟩,
  ⟨[5, 12], some 0⟩,
  ⟨[5, 12], some 14⟩,
  ⟨[5, 12], none⟩,
  ⟨[5, 13], none⟩,
  ⟨[5, 14], some 10⟩,
  ⟨[5, 14], some 14⟩,
  ⟨[5, 14], some 16⟩,
  ⟨[5, 14], some 18⟩,
  ⟨[5, 14], none⟩,
  ⟨[5, 15], some 0⟩,
  ⟨[5, 15], some 14⟩,
  ⟨[5, 15], some 16⟩,
  ⟨[5, 15], none⟩,
  ⟨[5, 16], some 16⟩,
  ⟨[5, 16], none⟩,
  ⟨[5, 1], some 0⟩
]

theorem words_rejected {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) :
    ∀ w ∈ words, ¬ M.accepts w := by
  intro w hw
  change w ∈ [⟨[4, 7], some 0⟩, ⟨[4, 7], some 8⟩, ⟨[4, 7], some 10⟩, ⟨[4, 7], some 14⟩, ⟨[4, 7], some 16⟩, ⟨[4, 7], some 18⟩, ⟨[4, 7], none⟩, ⟨[4, 8, 13], none⟩, ⟨[4, 8, 4], none⟩, ⟨[4, 8, 5], none⟩, ⟨[4, 8, 8], none⟩, ⟨[4, 8], some 8⟩, ⟨[4, 8], none⟩, ⟨[4, 9, 10], none⟩, ⟨[4, 9, 6, 3], some 4⟩, ⟨[4, 9, 8], some 6⟩, ⟨[4, 9], some 0⟩, ⟨[4, 9], some 10⟩, ⟨[4, 9], some 14⟩, ⟨[4, 9], some 16⟩, ⟨[4, 9], some 18⟩, ⟨[4, 9], none⟩, ⟨[4], some 0⟩, ⟨[4], some 2⟩, ⟨[4], some 4⟩, ⟨[4], some 6⟩, ⟨[4], some 8⟩, ⟨[4], some 10⟩, ⟨[4], some 12⟩, ⟨[4], some 14⟩, ⟨[4], some 16⟩, ⟨[4], some 18⟩, ⟨[4], none⟩, ⟨[5, 0], some 10⟩, ⟨[5, 0], some 14⟩, ⟨[5, 0], some 16⟩, ⟨[5, 0], some 18⟩, ⟨[5, 0], none⟩, ⟨[5, 10, 7], some 0⟩, ⟨[5, 10, 7], none⟩, ⟨[5, 10], some 0⟩, ⟨[5, 10], some 10⟩, ⟨[5, 10], some 14⟩, ⟨[5, 10], some 18⟩, ⟨[5, 10], none⟩, ⟨[5, 11, 10], none⟩, ⟨[5, 11, 14], none⟩, ⟨[5, 11], some 2⟩, ⟨[5, 12], some 0⟩, ⟨[5, 12], some 14⟩, ⟨[5, 12], none⟩, ⟨[5, 13], none⟩, ⟨[5, 14], some 10⟩, ⟨[5, 14], some 14⟩, ⟨[5, 14], some 16⟩, ⟨[5, 14], some 18⟩, ⟨[5, 14], none⟩, ⟨[5, 15], some 0⟩, ⟨[5, 15], some 14⟩, ⟨[5, 15], some 16⟩, ⟨[5, 15], none⟩, ⟨[5, 16], some 16⟩, ⟨[5, 16], none⟩, ⟨[5, 1], some 0⟩] at hw
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative041.row17.initial Agent104.DFASafety.NativeSamples.Negative041.row17.tail Agent104.DFASafety.NativeSamples.Negative041.row17_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative041.row19.initial Agent104.DFASafety.NativeSamples.Negative041.row19.tail Agent104.DFASafety.NativeSamples.Negative041.row19_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative041.row20.initial Agent104.DFASafety.NativeSamples.Negative041.row20.tail Agent104.DFASafety.NativeSamples.Negative041.row20_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative041.row22.initial Agent104.DFASafety.NativeSamples.Negative041.row22.tail Agent104.DFASafety.NativeSamples.Negative041.row22_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative041.row23.initial Agent104.DFASafety.NativeSamples.Negative041.row23.tail Agent104.DFASafety.NativeSamples.Negative041.row23_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative042.row00.initial Agent104.DFASafety.NativeSamples.Negative042.row00.tail Agent104.DFASafety.NativeSamples.Negative042.row00_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative042.row01.initial Agent104.DFASafety.NativeSamples.Negative042.row01.tail Agent104.DFASafety.NativeSamples.Negative042.row01_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative051.row06.initial Agent104.DFASafety.NativeSamples.Negative051.row06.tail Agent104.DFASafety.NativeSamples.Negative051.row06_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative042.row16.initial Agent104.DFASafety.NativeSamples.Negative042.row16.tail Agent104.DFASafety.NativeSamples.Negative042.row16_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative042.row17.initial Agent104.DFASafety.NativeSamples.Negative042.row17.tail Agent104.DFASafety.NativeSamples.Negative042.row17_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative042.row20.initial Agent104.DFASafety.NativeSamples.Negative042.row20.tail Agent104.DFASafety.NativeSamples.Negative042.row20_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative042.row10.initial Agent104.DFASafety.NativeSamples.Negative042.row10.tail Agent104.DFASafety.NativeSamples.Negative042.row10_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative042.row11.initial Agent104.DFASafety.NativeSamples.Negative042.row11.tail Agent104.DFASafety.NativeSamples.Negative042.row11_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative050.row04.initial Agent104.DFASafety.NativeSamples.Negative050.row04.tail Agent104.DFASafety.NativeSamples.Negative050.row04_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative050.row14.initial Agent104.DFASafety.NativeSamples.Negative050.row14.tail Agent104.DFASafety.NativeSamples.Negative050.row14_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative030.row11.initial Agent104.DFASafety.NativeSamples.Negative030.row11.tail Agent104.DFASafety.NativeSamples.Negative030.row11_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative042.row21.initial Agent104.DFASafety.NativeSamples.Negative042.row21.tail Agent104.DFASafety.NativeSamples.Negative042.row21_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative017.row09.initial Agent104.DFASafety.NativeSamples.Negative017.row09.tail Agent104.DFASafety.NativeSamples.Negative017.row09_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative043.row00.initial Agent104.DFASafety.NativeSamples.Negative043.row00.tail Agent104.DFASafety.NativeSamples.Negative043.row00_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative043.row01.initial Agent104.DFASafety.NativeSamples.Negative043.row01.tail Agent104.DFASafety.NativeSamples.Negative043.row01_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative043.row02.initial Agent104.DFASafety.NativeSamples.Negative043.row02.tail Agent104.DFASafety.NativeSamples.Negative043.row02_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative043.row03.initial Agent104.DFASafety.NativeSamples.Negative043.row03.tail Agent104.DFASafety.NativeSamples.Negative043.row03_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative043.row06.initial Agent104.DFASafety.NativeSamples.Negative043.row06.tail Agent104.DFASafety.NativeSamples.Negative043.row06_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative043.row07.initial Agent104.DFASafety.NativeSamples.Negative043.row07.tail Agent104.DFASafety.NativeSamples.Negative043.row07_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative043.row08.initial Agent104.DFASafety.NativeSamples.Negative043.row08.tail Agent104.DFASafety.NativeSamples.Negative043.row08_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative043.row09.initial Agent104.DFASafety.NativeSamples.Negative043.row09.tail Agent104.DFASafety.NativeSamples.Negative043.row09_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative043.row10.initial Agent104.DFASafety.NativeSamples.Negative043.row10.tail Agent104.DFASafety.NativeSamples.Negative043.row10_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative043.row11.initial Agent104.DFASafety.NativeSamples.Negative043.row11.tail Agent104.DFASafety.NativeSamples.Negative043.row11_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative043.row12.initial Agent104.DFASafety.NativeSamples.Negative043.row12.tail Agent104.DFASafety.NativeSamples.Negative043.row12_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative043.row13.initial Agent104.DFASafety.NativeSamples.Negative043.row13.tail Agent104.DFASafety.NativeSamples.Negative043.row13_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative043.row14.initial Agent104.DFASafety.NativeSamples.Negative043.row14.tail Agent104.DFASafety.NativeSamples.Negative043.row14_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative043.row15.initial Agent104.DFASafety.NativeSamples.Negative043.row15.tail Agent104.DFASafety.NativeSamples.Negative043.row15_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative043.row16.initial Agent104.DFASafety.NativeSamples.Negative043.row16.tail Agent104.DFASafety.NativeSamples.Negative043.row16_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative021.row05.initial Agent104.DFASafety.NativeSamples.Negative021.row05.tail Agent104.DFASafety.NativeSamples.Negative021.row05_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative021.row06.initial Agent104.DFASafety.NativeSamples.Negative021.row06.tail Agent104.DFASafety.NativeSamples.Negative021.row06_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative043.row20.initial Agent104.DFASafety.NativeSamples.Negative043.row20.tail Agent104.DFASafety.NativeSamples.Negative043.row20_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative043.row21.initial Agent104.DFASafety.NativeSamples.Negative043.row21.tail Agent104.DFASafety.NativeSamples.Negative043.row21_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative043.row22.initial Agent104.DFASafety.NativeSamples.Negative043.row22.tail Agent104.DFASafety.NativeSamples.Negative043.row22_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      (Agent104.DFASafety.TwentyStateLowerBound.certificate.negative ⟨9, by decide⟩).initial (Agent104.DFASafety.TwentyStateLowerBound.certificate.negative ⟨9, by decide⟩).tail (Agent104.DFASafety.TwentyStateLowerBound.negative_transitions_checked ⟨9, by decide⟩) _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative019.row15.initial Agent104.DFASafety.NativeSamples.Negative019.row15.tail Agent104.DFASafety.NativeSamples.Negative019.row15_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative044.row14.initial Agent104.DFASafety.NativeSamples.Negative044.row14.tail Agent104.DFASafety.NativeSamples.Negative044.row14_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative044.row16.initial Agent104.DFASafety.NativeSamples.Negative044.row16.tail Agent104.DFASafety.NativeSamples.Negative044.row16_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative044.row17.initial Agent104.DFASafety.NativeSamples.Negative044.row17.tail Agent104.DFASafety.NativeSamples.Negative044.row17_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      (Agent104.DFASafety.TwentyStateLowerBound.certificate.negative ⟨65, by decide⟩).initial (Agent104.DFASafety.TwentyStateLowerBound.certificate.negative ⟨65, by decide⟩).tail (Agent104.DFASafety.TwentyStateLowerBound.negative_transitions_checked ⟨65, by decide⟩) _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative044.row18.initial Agent104.DFASafety.NativeSamples.Negative044.row18.tail Agent104.DFASafety.NativeSamples.Negative044.row18_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative044.row23.initial Agent104.DFASafety.NativeSamples.Negative044.row23.tail Agent104.DFASafety.NativeSamples.Negative044.row23_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative059.row15.initial Agent104.DFASafety.NativeSamples.Negative059.row15.tail Agent104.DFASafety.NativeSamples.Negative059.row15_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative044.row19.initial Agent104.DFASafety.NativeSamples.Negative044.row19.tail Agent104.DFASafety.NativeSamples.Negative044.row19_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative045.row00.initial Agent104.DFASafety.NativeSamples.Negative045.row00.tail Agent104.DFASafety.NativeSamples.Negative045.row00_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative023.row09.initial Agent104.DFASafety.NativeSamples.Negative023.row09.tail Agent104.DFASafety.NativeSamples.Negative023.row09_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative045.row03.initial Agent104.DFASafety.NativeSamples.Negative045.row03.tail Agent104.DFASafety.NativeSamples.Negative045.row03_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative045.row04.initial Agent104.DFASafety.NativeSamples.Negative045.row04.tail Agent104.DFASafety.NativeSamples.Negative045.row04_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative011.row22.initial Agent104.DFASafety.NativeSamples.Negative011.row22.tail Agent104.DFASafety.NativeSamples.Negative011.row22_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative045.row07.initial Agent104.DFASafety.NativeSamples.Negative045.row07.tail Agent104.DFASafety.NativeSamples.Negative045.row07_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative045.row08.initial Agent104.DFASafety.NativeSamples.Negative045.row08.tail Agent104.DFASafety.NativeSamples.Negative045.row08_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative011.row23.initial Agent104.DFASafety.NativeSamples.Negative011.row23.tail Agent104.DFASafety.NativeSamples.Negative011.row23_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative045.row09.initial Agent104.DFASafety.NativeSamples.Negative045.row09.tail Agent104.DFASafety.NativeSamples.Negative045.row09_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative045.row10.initial Agent104.DFASafety.NativeSamples.Negative045.row10.tail Agent104.DFASafety.NativeSamples.Negative045.row10_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative012.row01.initial Agent104.DFASafety.NativeSamples.Negative012.row01.tail Agent104.DFASafety.NativeSamples.Negative012.row01_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative045.row11.initial Agent104.DFASafety.NativeSamples.Negative045.row11.tail Agent104.DFASafety.NativeSamples.Negative045.row11_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative023.row15.initial Agent104.DFASafety.NativeSamples.Negative023.row15.tail Agent104.DFASafety.NativeSamples.Negative023.row15_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative045.row12.initial Agent104.DFASafety.NativeSamples.Negative045.row12.tail Agent104.DFASafety.NativeSamples.Negative045.row12_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative045.row13.initial Agent104.DFASafety.NativeSamples.Negative045.row13.tail Agent104.DFASafety.NativeSamples.Negative045.row13_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative044.row00.initial Agent104.DFASafety.NativeSamples.Negative044.row00.tail Agent104.DFASafety.NativeSamples.Negative044.row00_checked
  cases hw

theorem word_index_mem : ∀ j : Fin 64, wordAt (576 + j.val) ∈ words := by
  decide +kernel

#print axioms words_rejected
#print axioms word_index_mem
end Agent104.DFASafety.Native22CoreFacts.Base.Part09
