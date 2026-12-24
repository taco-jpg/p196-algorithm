import P196.FoldedDFAMonitor.Native22CoreFacts.Data
import P196.FoldedDFAMonitor.NativeContinuation.Core
import P196.FoldedDFAMonitor.NativeSamples.Negative004
import P196.FoldedDFAMonitor.NativeSamples.Negative005
import P196.FoldedDFAMonitor.NativeSamples.Negative012
import P196.FoldedDFAMonitor.NativeSamples.Negative018
import P196.FoldedDFAMonitor.NativeSamples.Negative028
import P196.FoldedDFAMonitor.NativeSamples.Negative029
import P196.FoldedDFAMonitor.NativeSamples.Negative042
import P196.FoldedDFAMonitor.NativeSamples.Negative054
import P196.FoldedDFAMonitor.NativeSamples.Negative055
import P196.FoldedDFAMonitor.NativeSamples.Negative056
import P196.FoldedDFAMonitor.NativeSamples.Negative057
import P196.FoldedDFAMonitor.NativeSamples.Negative058
import P196.FoldedDFAMonitor.NativeSamples.Negative059
import P196.FoldedDFAMonitor.NativeSamples.Negative060
import P196.FoldedDFAMonitor.NativeSamples.Negative061
import P196.FoldedDFAMonitor.NativeSamples.Negative063

namespace Agent104.DFASafety.Native22CoreFacts.Base.Part12
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def words : List Word := [
  ⟨[6], some 0⟩,
  ⟨[6], some 2⟩,
  ⟨[6], some 4⟩,
  ⟨[6], some 6⟩,
  ⟨[6], some 8⟩,
  ⟨[6], some 10⟩,
  ⟨[6], some 12⟩,
  ⟨[6], some 14⟩,
  ⟨[6], some 16⟩,
  ⟨[6], some 18⟩,
  ⟨[6], none⟩,
  ⟨[7, 0], some 6⟩,
  ⟨[7, 14], some 14⟩,
  ⟨[7, 1], some 0⟩,
  ⟨[7, 1], some 10⟩,
  ⟨[7, 1], some 16⟩,
  ⟨[7, 1], some 18⟩,
  ⟨[7, 1], none⟩,
  ⟨[7, 2], some 0⟩,
  ⟨[7, 2], some 10⟩,
  ⟨[7, 2], some 14⟩,
  ⟨[7, 2], some 16⟩,
  ⟨[7, 2], some 18⟩,
  ⟨[7, 2], none⟩,
  ⟨[7, 3, 2], none⟩,
  ⟨[7, 3], some 0⟩,
  ⟨[7, 3], some 10⟩,
  ⟨[7, 3], some 14⟩,
  ⟨[7, 3], some 18⟩,
  ⟨[7, 3], none⟩,
  ⟨[7, 4], some 10⟩,
  ⟨[7, 4], some 18⟩,
  ⟨[7, 4], none⟩,
  ⟨[7, 7, 11, 10], none⟩,
  ⟨[7, 7], some 0⟩,
  ⟨[7, 7], some 10⟩,
  ⟨[7, 7], some 14⟩,
  ⟨[7, 7], some 18⟩,
  ⟨[7, 7], none⟩,
  ⟨[7, 8], some 6⟩,
  ⟨[7, 8], some 10⟩,
  ⟨[7, 9], some 0⟩,
  ⟨[7, 9], some 4⟩,
  ⟨[7, 9], some 10⟩,
  ⟨[7, 9], some 14⟩,
  ⟨[7, 9], some 16⟩,
  ⟨[7, 9], some 18⟩,
  ⟨[7, 9], none⟩,
  ⟨[7], some 0⟩,
  ⟨[7], some 2⟩,
  ⟨[7], some 4⟩,
  ⟨[7], some 6⟩,
  ⟨[7], some 8⟩,
  ⟨[7], some 10⟩,
  ⟨[7], some 12⟩,
  ⟨[7], some 14⟩,
  ⟨[7], some 16⟩,
  ⟨[7], none⟩,
  ⟨[8, 10], some 4⟩,
  ⟨[8, 11], none⟩,
  ⟨[8, 15], some 16⟩,
  ⟨[8, 3], some 10⟩,
  ⟨[8, 7], some 0⟩,
  ⟨[8, 8, 1], none⟩
]

theorem words_rejected {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) :
    ∀ w ∈ words, ¬ M.accepts w := by
  intro w hw
  change w ∈ [⟨[6], some 0⟩, ⟨[6], some 2⟩, ⟨[6], some 4⟩, ⟨[6], some 6⟩, ⟨[6], some 8⟩, ⟨[6], some 10⟩, ⟨[6], some 12⟩, ⟨[6], some 14⟩, ⟨[6], some 16⟩, ⟨[6], some 18⟩, ⟨[6], none⟩, ⟨[7, 0], some 6⟩, ⟨[7, 14], some 14⟩, ⟨[7, 1], some 0⟩, ⟨[7, 1], some 10⟩, ⟨[7, 1], some 16⟩, ⟨[7, 1], some 18⟩, ⟨[7, 1], none⟩, ⟨[7, 2], some 0⟩, ⟨[7, 2], some 10⟩, ⟨[7, 2], some 14⟩, ⟨[7, 2], some 16⟩, ⟨[7, 2], some 18⟩, ⟨[7, 2], none⟩, ⟨[7, 3, 2], none⟩, ⟨[7, 3], some 0⟩, ⟨[7, 3], some 10⟩, ⟨[7, 3], some 14⟩, ⟨[7, 3], some 18⟩, ⟨[7, 3], none⟩, ⟨[7, 4], some 10⟩, ⟨[7, 4], some 18⟩, ⟨[7, 4], none⟩, ⟨[7, 7, 11, 10], none⟩, ⟨[7, 7], some 0⟩, ⟨[7, 7], some 10⟩, ⟨[7, 7], some 14⟩, ⟨[7, 7], some 18⟩, ⟨[7, 7], none⟩, ⟨[7, 8], some 6⟩, ⟨[7, 8], some 10⟩, ⟨[7, 9], some 0⟩, ⟨[7, 9], some 4⟩, ⟨[7, 9], some 10⟩, ⟨[7, 9], some 14⟩, ⟨[7, 9], some 16⟩, ⟨[7, 9], some 18⟩, ⟨[7, 9], none⟩, ⟨[7], some 0⟩, ⟨[7], some 2⟩, ⟨[7], some 4⟩, ⟨[7], some 6⟩, ⟨[7], some 8⟩, ⟨[7], some 10⟩, ⟨[7], some 12⟩, ⟨[7], some 14⟩, ⟨[7], some 16⟩, ⟨[7], none⟩, ⟨[8, 10], some 4⟩, ⟨[8, 11], none⟩, ⟨[8, 15], some 16⟩, ⟨[8, 3], some 10⟩, ⟨[8, 7], some 0⟩, ⟨[8, 8, 1], none⟩] at hw
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative054.row10.initial Agent104.DFASafety.NativeSamples.Negative054.row10.tail Agent104.DFASafety.NativeSamples.Negative054.row10_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative054.row11.initial Agent104.DFASafety.NativeSamples.Negative054.row11.tail Agent104.DFASafety.NativeSamples.Negative054.row11_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative054.row12.initial Agent104.DFASafety.NativeSamples.Negative054.row12.tail Agent104.DFASafety.NativeSamples.Negative054.row12_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative054.row13.initial Agent104.DFASafety.NativeSamples.Negative054.row13.tail Agent104.DFASafety.NativeSamples.Negative054.row13_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative054.row14.initial Agent104.DFASafety.NativeSamples.Negative054.row14.tail Agent104.DFASafety.NativeSamples.Negative054.row14_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative054.row15.initial Agent104.DFASafety.NativeSamples.Negative054.row15.tail Agent104.DFASafety.NativeSamples.Negative054.row15_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative054.row16.initial Agent104.DFASafety.NativeSamples.Negative054.row16.tail Agent104.DFASafety.NativeSamples.Negative054.row16_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative054.row17.initial Agent104.DFASafety.NativeSamples.Negative054.row17.tail Agent104.DFASafety.NativeSamples.Negative054.row17_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative054.row18.initial Agent104.DFASafety.NativeSamples.Negative054.row18.tail Agent104.DFASafety.NativeSamples.Negative054.row18_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative054.row19.initial Agent104.DFASafety.NativeSamples.Negative054.row19.tail Agent104.DFASafety.NativeSamples.Negative054.row19_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative054.row20.initial Agent104.DFASafety.NativeSamples.Negative054.row20.tail Agent104.DFASafety.NativeSamples.Negative054.row20_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative054.row22.initial Agent104.DFASafety.NativeSamples.Negative054.row22.tail Agent104.DFASafety.NativeSamples.Negative054.row22_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative056.row10.initial Agent104.DFASafety.NativeSamples.Negative056.row10.tail Agent104.DFASafety.NativeSamples.Negative056.row10_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative055.row07.initial Agent104.DFASafety.NativeSamples.Negative055.row07.tail Agent104.DFASafety.NativeSamples.Negative055.row07_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative055.row09.initial Agent104.DFASafety.NativeSamples.Negative055.row09.tail Agent104.DFASafety.NativeSamples.Negative055.row09_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative055.row10.initial Agent104.DFASafety.NativeSamples.Negative055.row10.tail Agent104.DFASafety.NativeSamples.Negative055.row10_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative004.row16.initial Agent104.DFASafety.NativeSamples.Negative004.row16.tail Agent104.DFASafety.NativeSamples.Negative004.row16_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative055.row11.initial Agent104.DFASafety.NativeSamples.Negative055.row11.tail Agent104.DFASafety.NativeSamples.Negative055.row11_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative057.row13.initial Agent104.DFASafety.NativeSamples.Negative057.row13.tail Agent104.DFASafety.NativeSamples.Negative057.row13_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative057.row16.initial Agent104.DFASafety.NativeSamples.Negative057.row16.tail Agent104.DFASafety.NativeSamples.Negative057.row16_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative028.row12.initial Agent104.DFASafety.NativeSamples.Negative028.row12.tail Agent104.DFASafety.NativeSamples.Negative028.row12_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative058.row00.initial Agent104.DFASafety.NativeSamples.Negative058.row00.tail Agent104.DFASafety.NativeSamples.Negative058.row00_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative058.row01.initial Agent104.DFASafety.NativeSamples.Negative058.row01.tail Agent104.DFASafety.NativeSamples.Negative058.row01_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative058.row02.initial Agent104.DFASafety.NativeSamples.Negative058.row02.tail Agent104.DFASafety.NativeSamples.Negative058.row02_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative058.row13.initial Agent104.DFASafety.NativeSamples.Negative058.row13.tail Agent104.DFASafety.NativeSamples.Negative058.row13_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative058.row06.initial Agent104.DFASafety.NativeSamples.Negative058.row06.tail Agent104.DFASafety.NativeSamples.Negative058.row06_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative004.row19.initial Agent104.DFASafety.NativeSamples.Negative004.row19.tail Agent104.DFASafety.NativeSamples.Negative004.row19_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative058.row10.initial Agent104.DFASafety.NativeSamples.Negative058.row10.tail Agent104.DFASafety.NativeSamples.Negative058.row10_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative058.row11.initial Agent104.DFASafety.NativeSamples.Negative058.row11.tail Agent104.DFASafety.NativeSamples.Negative058.row11_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative058.row12.initial Agent104.DFASafety.NativeSamples.Negative058.row12.tail Agent104.DFASafety.NativeSamples.Negative058.row12_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative058.row17.initial Agent104.DFASafety.NativeSamples.Negative058.row17.tail Agent104.DFASafety.NativeSamples.Negative058.row17_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative058.row18.initial Agent104.DFASafety.NativeSamples.Negative058.row18.tail Agent104.DFASafety.NativeSamples.Negative058.row18_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative058.row19.initial Agent104.DFASafety.NativeSamples.Negative058.row19.tail Agent104.DFASafety.NativeSamples.Negative058.row19_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative059.row18.initial Agent104.DFASafety.NativeSamples.Negative059.row18.tail Agent104.DFASafety.NativeSamples.Negative059.row18_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative059.row11.initial Agent104.DFASafety.NativeSamples.Negative059.row11.tail Agent104.DFASafety.NativeSamples.Negative059.row11_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative059.row14.initial Agent104.DFASafety.NativeSamples.Negative059.row14.tail Agent104.DFASafety.NativeSamples.Negative059.row14_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative059.row15.initial Agent104.DFASafety.NativeSamples.Negative059.row15.tail Agent104.DFASafety.NativeSamples.Negative059.row15_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative005.row08.initial Agent104.DFASafety.NativeSamples.Negative005.row08.tail Agent104.DFASafety.NativeSamples.Negative005.row08_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative059.row16.initial Agent104.DFASafety.NativeSamples.Negative059.row16.tail Agent104.DFASafety.NativeSamples.Negative059.row16_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative060.row00.initial Agent104.DFASafety.NativeSamples.Negative060.row00.tail Agent104.DFASafety.NativeSamples.Negative060.row00_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative060.row02.initial Agent104.DFASafety.NativeSamples.Negative060.row02.tail Agent104.DFASafety.NativeSamples.Negative060.row02_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative060.row05.initial Agent104.DFASafety.NativeSamples.Negative060.row05.tail Agent104.DFASafety.NativeSamples.Negative060.row05_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative012.row12.initial Agent104.DFASafety.NativeSamples.Negative012.row12.tail Agent104.DFASafety.NativeSamples.Negative012.row12_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative029.row13.initial Agent104.DFASafety.NativeSamples.Negative029.row13.tail Agent104.DFASafety.NativeSamples.Negative029.row13_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative060.row08.initial Agent104.DFASafety.NativeSamples.Negative060.row08.tail Agent104.DFASafety.NativeSamples.Negative060.row08_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative060.row09.initial Agent104.DFASafety.NativeSamples.Negative060.row09.tail Agent104.DFASafety.NativeSamples.Negative060.row09_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative060.row10.initial Agent104.DFASafety.NativeSamples.Negative060.row10.tail Agent104.DFASafety.NativeSamples.Negative060.row10_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative060.row11.initial Agent104.DFASafety.NativeSamples.Negative060.row11.tail Agent104.DFASafety.NativeSamples.Negative060.row11_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative060.row13.initial Agent104.DFASafety.NativeSamples.Negative060.row13.tail Agent104.DFASafety.NativeSamples.Negative060.row13_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative060.row14.initial Agent104.DFASafety.NativeSamples.Negative060.row14.tail Agent104.DFASafety.NativeSamples.Negative060.row14_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative060.row15.initial Agent104.DFASafety.NativeSamples.Negative060.row15.tail Agent104.DFASafety.NativeSamples.Negative060.row15_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative060.row16.initial Agent104.DFASafety.NativeSamples.Negative060.row16.tail Agent104.DFASafety.NativeSamples.Negative060.row16_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative060.row17.initial Agent104.DFASafety.NativeSamples.Negative060.row17.tail Agent104.DFASafety.NativeSamples.Negative060.row17_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative060.row18.initial Agent104.DFASafety.NativeSamples.Negative060.row18.tail Agent104.DFASafety.NativeSamples.Negative060.row18_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative060.row19.initial Agent104.DFASafety.NativeSamples.Negative060.row19.tail Agent104.DFASafety.NativeSamples.Negative060.row19_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative060.row20.initial Agent104.DFASafety.NativeSamples.Negative060.row20.tail Agent104.DFASafety.NativeSamples.Negative060.row20_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative060.row21.initial Agent104.DFASafety.NativeSamples.Negative060.row21.tail Agent104.DFASafety.NativeSamples.Negative060.row21_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative060.row22.initial Agent104.DFASafety.NativeSamples.Negative060.row22.tail Agent104.DFASafety.NativeSamples.Negative060.row22_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative018.row09.initial Agent104.DFASafety.NativeSamples.Negative018.row09.tail Agent104.DFASafety.NativeSamples.Negative018.row09_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative061.row07.initial Agent104.DFASafety.NativeSamples.Negative061.row07.tail Agent104.DFASafety.NativeSamples.Negative061.row07_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative042.row00.initial Agent104.DFASafety.NativeSamples.Negative042.row00.tail Agent104.DFASafety.NativeSamples.Negative042.row00_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative063.row03.initial Agent104.DFASafety.NativeSamples.Negative063.row03.tail Agent104.DFASafety.NativeSamples.Negative063.row03_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative063.row15.initial Agent104.DFASafety.NativeSamples.Negative063.row15.tail Agent104.DFASafety.NativeSamples.Negative063.row15_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative018.row09.initial Agent104.DFASafety.NativeSamples.Negative018.row09.tail Agent104.DFASafety.NativeSamples.Negative018.row09_checked _ (by decide +kernel)
  cases hw

theorem word_index_mem : ∀ j : Fin 64, wordAt (768 + j.val) ∈ words := by
  decide +kernel

#print axioms words_rejected
#print axioms word_index_mem
end Agent104.DFASafety.Native22CoreFacts.Base.Part12
