import P196.FoldedDFAMonitor.Native22CoreFacts.Data
import P196.FoldedDFAMonitor.NativeContinuation.Core
import P196.FoldedDFAMonitor.NativeSamples.Negative002
import P196.FoldedDFAMonitor.NativeSamples.Negative003
import P196.FoldedDFAMonitor.NativeSamples.Negative005
import P196.FoldedDFAMonitor.NativeSamples.Negative006
import P196.FoldedDFAMonitor.NativeSamples.Negative007
import P196.FoldedDFAMonitor.NativeSamples.Negative017
import P196.FoldedDFAMonitor.NativeSamples.Negative018
import P196.FoldedDFAMonitor.NativeSamples.Negative028
import P196.FoldedDFAMonitor.NativeSamples.Negative030
import P196.FoldedDFAMonitor.NativeSamples.Negative033
import P196.FoldedDFAMonitor.NativeSamples.Negative048
import P196.FoldedDFAMonitor.NativeSamples.Negative049
import P196.FoldedDFAMonitor.NativeSamples.Negative050
import P196.FoldedDFAMonitor.NativeSamples.Negative051
import P196.FoldedDFAMonitor.NativeSamples.Negative052
import P196.FoldedDFAMonitor.NativeSamples.Negative053
import P196.FoldedDFAMonitor.NativeSamples.Negative054
import P196.FoldedDFAMonitor.NativeSamples.Negative056
import P196.FoldedDFAMonitor.NativeSamples.Negative057
import P196.FoldedDFAMonitor.TwentyOneStateLowerBound.NegativeParts.Part01
import P196.FoldedDFAMonitor.TwentyStateLowerBound.Checks

namespace Agent104.DFASafety.Native22CoreFacts.Base.Part11
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def words : List Word := [
  ⟨[5], some 18⟩,
  ⟨[5], none⟩,
  ⟨[6, 10, 10], none⟩,
  ⟨[6, 10, 13], none⟩,
  ⟨[6, 10, 5], none⟩,
  ⟨[6, 10, 9], none⟩,
  ⟨[6, 10], some 8⟩,
  ⟨[6, 10], some 16⟩,
  ⟨[6, 10], none⟩,
  ⟨[6, 13, 7], some 18⟩,
  ⟨[6, 13], some 0⟩,
  ⟨[6, 13], some 2⟩,
  ⟨[6, 13], some 4⟩,
  ⟨[6, 13], some 6⟩,
  ⟨[6, 13], some 8⟩,
  ⟨[6, 13], some 10⟩,
  ⟨[6, 13], some 12⟩,
  ⟨[6, 13], some 14⟩,
  ⟨[6, 13], some 16⟩,
  ⟨[6, 14], some 14⟩,
  ⟨[6, 14], some 16⟩,
  ⟨[6, 14], some 18⟩,
  ⟨[6, 14], none⟩,
  ⟨[6, 1], some 16⟩,
  ⟨[6, 1], some 18⟩,
  ⟨[6, 1], none⟩,
  ⟨[6, 2], some 0⟩,
  ⟨[6, 2], some 10⟩,
  ⟨[6, 2], some 14⟩,
  ⟨[6, 2], some 16⟩,
  ⟨[6, 2], none⟩,
  ⟨[6, 3, 2], none⟩,
  ⟨[6, 3], some 0⟩,
  ⟨[6, 3], some 10⟩,
  ⟨[6, 3], some 12⟩,
  ⟨[6, 3], some 16⟩,
  ⟨[6, 3], some 18⟩,
  ⟨[6, 3], none⟩,
  ⟨[6, 4], some 0⟩,
  ⟨[6, 4], some 10⟩,
  ⟨[6, 4], none⟩,
  ⟨[6, 5], some 0⟩,
  ⟨[6, 5], some 10⟩,
  ⟨[6, 5], some 16⟩,
  ⟨[6, 5], some 18⟩,
  ⟨[6, 5], none⟩,
  ⟨[6, 6, 5], none⟩,
  ⟨[6, 7, 7], some 0⟩,
  ⟨[6, 7], some 0⟩,
  ⟨[6, 7], some 10⟩,
  ⟨[6, 7], some 14⟩,
  ⟨[6, 7], some 16⟩,
  ⟨[6, 7], some 18⟩,
  ⟨[6, 7], none⟩,
  ⟨[6, 8, 11], none⟩,
  ⟨[6, 8, 7], none⟩,
  ⟨[6, 8], some 0⟩,
  ⟨[6, 8], none⟩,
  ⟨[6, 9], some 0⟩,
  ⟨[6, 9], some 4⟩,
  ⟨[6, 9], some 10⟩,
  ⟨[6, 9], some 14⟩,
  ⟨[6, 9], some 16⟩,
  ⟨[6, 9], none⟩
]

theorem words_rejected {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) :
    ∀ w ∈ words, ¬ M.accepts w := by
  intro w hw
  change w ∈ [⟨[5], some 18⟩, ⟨[5], none⟩, ⟨[6, 10, 10], none⟩, ⟨[6, 10, 13], none⟩, ⟨[6, 10, 5], none⟩, ⟨[6, 10, 9], none⟩, ⟨[6, 10], some 8⟩, ⟨[6, 10], some 16⟩, ⟨[6, 10], none⟩, ⟨[6, 13, 7], some 18⟩, ⟨[6, 13], some 0⟩, ⟨[6, 13], some 2⟩, ⟨[6, 13], some 4⟩, ⟨[6, 13], some 6⟩, ⟨[6, 13], some 8⟩, ⟨[6, 13], some 10⟩, ⟨[6, 13], some 12⟩, ⟨[6, 13], some 14⟩, ⟨[6, 13], some 16⟩, ⟨[6, 14], some 14⟩, ⟨[6, 14], some 16⟩, ⟨[6, 14], some 18⟩, ⟨[6, 14], none⟩, ⟨[6, 1], some 16⟩, ⟨[6, 1], some 18⟩, ⟨[6, 1], none⟩, ⟨[6, 2], some 0⟩, ⟨[6, 2], some 10⟩, ⟨[6, 2], some 14⟩, ⟨[6, 2], some 16⟩, ⟨[6, 2], none⟩, ⟨[6, 3, 2], none⟩, ⟨[6, 3], some 0⟩, ⟨[6, 3], some 10⟩, ⟨[6, 3], some 12⟩, ⟨[6, 3], some 16⟩, ⟨[6, 3], some 18⟩, ⟨[6, 3], none⟩, ⟨[6, 4], some 0⟩, ⟨[6, 4], some 10⟩, ⟨[6, 4], none⟩, ⟨[6, 5], some 0⟩, ⟨[6, 5], some 10⟩, ⟨[6, 5], some 16⟩, ⟨[6, 5], some 18⟩, ⟨[6, 5], none⟩, ⟨[6, 6, 5], none⟩, ⟨[6, 7, 7], some 0⟩, ⟨[6, 7], some 0⟩, ⟨[6, 7], some 10⟩, ⟨[6, 7], some 14⟩, ⟨[6, 7], some 16⟩, ⟨[6, 7], some 18⟩, ⟨[6, 7], none⟩, ⟨[6, 8, 11], none⟩, ⟨[6, 8, 7], none⟩, ⟨[6, 8], some 0⟩, ⟨[6, 8], none⟩, ⟨[6, 9], some 0⟩, ⟨[6, 9], some 4⟩, ⟨[6, 9], some 10⟩, ⟨[6, 9], some 14⟩, ⟨[6, 9], some 16⟩, ⟨[6, 9], none⟩] at hw
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative048.row18.initial Agent104.DFASafety.NativeSamples.Negative048.row18.tail Agent104.DFASafety.NativeSamples.Negative048.row18_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative048.row19.initial Agent104.DFASafety.NativeSamples.Negative048.row19.tail Agent104.DFASafety.NativeSamples.Negative048.row19_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative056.row02.initial Agent104.DFASafety.NativeSamples.Negative056.row02.tail Agent104.DFASafety.NativeSamples.Negative056.row02_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative030.row08.initial Agent104.DFASafety.NativeSamples.Negative030.row08.tail Agent104.DFASafety.NativeSamples.Negative030.row08_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative030.row07.initial Agent104.DFASafety.NativeSamples.Negative030.row07.tail Agent104.DFASafety.NativeSamples.Negative030.row07_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative006.row02.initial Agent104.DFASafety.NativeSamples.Negative006.row02.tail Agent104.DFASafety.NativeSamples.Negative006.row02_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative018.row01.initial Agent104.DFASafety.NativeSamples.Negative018.row01.tail Agent104.DFASafety.NativeSamples.Negative018.row01_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative049.row13.initial Agent104.DFASafety.NativeSamples.Negative049.row13.tail Agent104.DFASafety.NativeSamples.Negative049.row13_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative049.row14.initial Agent104.DFASafety.NativeSamples.Negative049.row14.tail Agent104.DFASafety.NativeSamples.Negative049.row14_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part01.row07.initial Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part01.row07.tail Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part01.row07_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative050.row07.initial Agent104.DFASafety.NativeSamples.Negative050.row07.tail Agent104.DFASafety.NativeSamples.Negative050.row07_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative050.row08.initial Agent104.DFASafety.NativeSamples.Negative050.row08.tail Agent104.DFASafety.NativeSamples.Negative050.row08_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative033.row04.initial Agent104.DFASafety.NativeSamples.Negative033.row04.tail Agent104.DFASafety.NativeSamples.Negative033.row04_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative050.row09.initial Agent104.DFASafety.NativeSamples.Negative050.row09.tail Agent104.DFASafety.NativeSamples.Negative050.row09_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative050.row10.initial Agent104.DFASafety.NativeSamples.Negative050.row10.tail Agent104.DFASafety.NativeSamples.Negative050.row10_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative050.row11.initial Agent104.DFASafety.NativeSamples.Negative050.row11.tail Agent104.DFASafety.NativeSamples.Negative050.row11_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative050.row12.initial Agent104.DFASafety.NativeSamples.Negative050.row12.tail Agent104.DFASafety.NativeSamples.Negative050.row12_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative017.row19.initial Agent104.DFASafety.NativeSamples.Negative017.row19.tail Agent104.DFASafety.NativeSamples.Negative017.row19_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative050.row13.initial Agent104.DFASafety.NativeSamples.Negative050.row13.tail Agent104.DFASafety.NativeSamples.Negative050.row13_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative050.row16.initial Agent104.DFASafety.NativeSamples.Negative050.row16.tail Agent104.DFASafety.NativeSamples.Negative050.row16_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative057.row12.initial Agent104.DFASafety.NativeSamples.Negative057.row12.tail Agent104.DFASafety.NativeSamples.Negative057.row12_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative050.row17.initial Agent104.DFASafety.NativeSamples.Negative050.row17.tail Agent104.DFASafety.NativeSamples.Negative050.row17_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative050.row18.initial Agent104.DFASafety.NativeSamples.Negative050.row18.tail Agent104.DFASafety.NativeSamples.Negative050.row18_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative002.row10.initial Agent104.DFASafety.NativeSamples.Negative002.row10.tail Agent104.DFASafety.NativeSamples.Negative002.row10_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative049.row08.initial Agent104.DFASafety.NativeSamples.Negative049.row08.tail Agent104.DFASafety.NativeSamples.Negative049.row08_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative049.row09.initial Agent104.DFASafety.NativeSamples.Negative049.row09.tail Agent104.DFASafety.NativeSamples.Negative049.row09_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative051.row15.initial Agent104.DFASafety.NativeSamples.Negative051.row15.tail Agent104.DFASafety.NativeSamples.Negative051.row15_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative051.row19.initial Agent104.DFASafety.NativeSamples.Negative051.row19.tail Agent104.DFASafety.NativeSamples.Negative051.row19_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative051.row20.initial Agent104.DFASafety.NativeSamples.Negative051.row20.tail Agent104.DFASafety.NativeSamples.Negative051.row20_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative051.row21.initial Agent104.DFASafety.NativeSamples.Negative051.row21.tail Agent104.DFASafety.NativeSamples.Negative051.row21_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative052.row00.initial Agent104.DFASafety.NativeSamples.Negative052.row00.tail Agent104.DFASafety.NativeSamples.Negative052.row00_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative052.row12.initial Agent104.DFASafety.NativeSamples.Negative052.row12.tail Agent104.DFASafety.NativeSamples.Negative052.row12_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative052.row04.initial Agent104.DFASafety.NativeSamples.Negative052.row04.tail Agent104.DFASafety.NativeSamples.Negative052.row04_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative052.row07.initial Agent104.DFASafety.NativeSamples.Negative052.row07.tail Agent104.DFASafety.NativeSamples.Negative052.row07_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative028.row01.initial Agent104.DFASafety.NativeSamples.Negative028.row01.tail Agent104.DFASafety.NativeSamples.Negative028.row01_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative052.row08.initial Agent104.DFASafety.NativeSamples.Negative052.row08.tail Agent104.DFASafety.NativeSamples.Negative052.row08_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative052.row09.initial Agent104.DFASafety.NativeSamples.Negative052.row09.tail Agent104.DFASafety.NativeSamples.Negative052.row09_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative052.row10.initial Agent104.DFASafety.NativeSamples.Negative052.row10.tail Agent104.DFASafety.NativeSamples.Negative052.row10_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative052.row14.initial Agent104.DFASafety.NativeSamples.Negative052.row14.tail Agent104.DFASafety.NativeSamples.Negative052.row14_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative052.row18.initial Agent104.DFASafety.NativeSamples.Negative052.row18.tail Agent104.DFASafety.NativeSamples.Negative052.row18_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative052.row19.initial Agent104.DFASafety.NativeSamples.Negative052.row19.tail Agent104.DFASafety.NativeSamples.Negative052.row19_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative052.row22.initial Agent104.DFASafety.NativeSamples.Negative052.row22.tail Agent104.DFASafety.NativeSamples.Negative052.row22_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative052.row23.initial Agent104.DFASafety.NativeSamples.Negative052.row23.tail Agent104.DFASafety.NativeSamples.Negative052.row23_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative053.row00.initial Agent104.DFASafety.NativeSamples.Negative053.row00.tail Agent104.DFASafety.NativeSamples.Negative053.row00_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative053.row01.initial Agent104.DFASafety.NativeSamples.Negative053.row01.tail Agent104.DFASafety.NativeSamples.Negative053.row01_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative053.row02.initial Agent104.DFASafety.NativeSamples.Negative053.row02.tail Agent104.DFASafety.NativeSamples.Negative053.row02_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative005.row12.initial Agent104.DFASafety.NativeSamples.Negative005.row12.tail Agent104.DFASafety.NativeSamples.Negative005.row12_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative053.row16.initial Agent104.DFASafety.NativeSamples.Negative053.row16.tail Agent104.DFASafety.NativeSamples.Negative053.row16_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative053.row09.initial Agent104.DFASafety.NativeSamples.Negative053.row09.tail Agent104.DFASafety.NativeSamples.Negative053.row09_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative053.row12.initial Agent104.DFASafety.NativeSamples.Negative053.row12.tail Agent104.DFASafety.NativeSamples.Negative053.row12_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative053.row13.initial Agent104.DFASafety.NativeSamples.Negative053.row13.tail Agent104.DFASafety.NativeSamples.Negative053.row13_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative003.row03.initial Agent104.DFASafety.NativeSamples.Negative003.row03.tail Agent104.DFASafety.NativeSamples.Negative003.row03_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative053.row14.initial Agent104.DFASafety.NativeSamples.Negative053.row14.tail Agent104.DFASafety.NativeSamples.Negative053.row14_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative053.row15.initial Agent104.DFASafety.NativeSamples.Negative053.row15.tail Agent104.DFASafety.NativeSamples.Negative053.row15_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative007.row00.initial Agent104.DFASafety.NativeSamples.Negative007.row00.tail Agent104.DFASafety.NativeSamples.Negative007.row00_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      (Agent104.DFASafety.TwentyStateLowerBound.certificate.negative ⟨151, by decide⟩).initial (Agent104.DFASafety.TwentyStateLowerBound.certificate.negative ⟨151, by decide⟩).tail (Agent104.DFASafety.TwentyStateLowerBound.negative_transitions_checked ⟨151, by decide⟩) _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative053.row18.initial Agent104.DFASafety.NativeSamples.Negative053.row18.tail Agent104.DFASafety.NativeSamples.Negative053.row18_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative053.row21.initial Agent104.DFASafety.NativeSamples.Negative053.row21.tail Agent104.DFASafety.NativeSamples.Negative053.row21_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative053.row23.initial Agent104.DFASafety.NativeSamples.Negative053.row23.tail Agent104.DFASafety.NativeSamples.Negative053.row23_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative054.row01.initial Agent104.DFASafety.NativeSamples.Negative054.row01.tail Agent104.DFASafety.NativeSamples.Negative054.row01_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative054.row03.initial Agent104.DFASafety.NativeSamples.Negative054.row03.tail Agent104.DFASafety.NativeSamples.Negative054.row03_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative054.row04.initial Agent104.DFASafety.NativeSamples.Negative054.row04.tail Agent104.DFASafety.NativeSamples.Negative054.row04_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative003.row08.initial Agent104.DFASafety.NativeSamples.Negative003.row08.tail Agent104.DFASafety.NativeSamples.Negative003.row08_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative054.row05.initial Agent104.DFASafety.NativeSamples.Negative054.row05.tail Agent104.DFASafety.NativeSamples.Negative054.row05_checked
  cases hw

theorem word_index_mem : ∀ j : Fin 64, wordAt (704 + j.val) ∈ words := by
  decide +kernel

#print axioms words_rejected
#print axioms word_index_mem
end Agent104.DFASafety.Native22CoreFacts.Base.Part11
