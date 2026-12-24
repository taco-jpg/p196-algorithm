import P196.FoldedDFAMonitor.Native22CoreFacts.Data
import P196.FoldedDFAMonitor.NativeContinuation.Core
import P196.FoldedDFAMonitor.NativeSamples.Negative004
import P196.FoldedDFAMonitor.NativeSamples.Negative006
import P196.FoldedDFAMonitor.NativeSamples.Negative022
import P196.FoldedDFAMonitor.NativeSamples.Negative025
import P196.FoldedDFAMonitor.NativeSamples.Negative030
import P196.FoldedDFAMonitor.NativeSamples.Negative033
import P196.FoldedDFAMonitor.NativeSamples.Negative035
import P196.FoldedDFAMonitor.NativeSamples.Negative036
import P196.FoldedDFAMonitor.NativeSamples.Negative037
import P196.FoldedDFAMonitor.NativeSamples.Negative039
import P196.FoldedDFAMonitor.NativeSamples.Negative040
import P196.FoldedDFAMonitor.NativeSamples.Negative041
import P196.FoldedDFAMonitor.NativeSamples.Negative042
import P196.FoldedDFAMonitor.NativeSamples.Negative050
import P196.FoldedDFAMonitor.NativeSamples.Negative051
import P196.FoldedDFAMonitor.NativeSamples.Negative054

namespace Agent104.DFASafety.Native22CoreFacts.Base.Part08
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def words : List Word := [
  ⟨[4, 11, 5], none⟩,
  ⟨[4, 11, 7], some 0⟩,
  ⟨[4, 11, 9], none⟩,
  ⟨[4, 11], some 0⟩,
  ⟨[4, 11], some 2⟩,
  ⟨[4, 11], some 4⟩,
  ⟨[4, 11], some 8⟩,
  ⟨[4, 11], some 10⟩,
  ⟨[4, 11], some 12⟩,
  ⟨[4, 11], some 16⟩,
  ⟨[4, 11], some 18⟩,
  ⟨[4, 11], none⟩,
  ⟨[4, 12, 13], none⟩,
  ⟨[4, 12], some 16⟩,
  ⟨[4, 13], some 0⟩,
  ⟨[4, 13], some 10⟩,
  ⟨[4, 13], some 12⟩,
  ⟨[4, 13], some 14⟩,
  ⟨[4, 13], some 16⟩,
  ⟨[4, 13], some 18⟩,
  ⟨[4, 13], none⟩,
  ⟨[4, 14], some 10⟩,
  ⟨[4, 14], some 14⟩,
  ⟨[4, 14], some 16⟩,
  ⟨[4, 14], some 18⟩,
  ⟨[4, 14], none⟩,
  ⟨[4, 1], some 10⟩,
  ⟨[4, 1], some 14⟩,
  ⟨[4, 1], some 16⟩,
  ⟨[4, 1], some 18⟩,
  ⟨[4, 1], none⟩,
  ⟨[4, 2], some 0⟩,
  ⟨[4, 2], some 10⟩,
  ⟨[4, 2], some 14⟩,
  ⟨[4, 2], some 16⟩,
  ⟨[4, 2], some 18⟩,
  ⟨[4, 2], none⟩,
  ⟨[4, 3, 10], none⟩,
  ⟨[4, 3, 7], none⟩,
  ⟨[4, 3], some 0⟩,
  ⟨[4, 3], some 10⟩,
  ⟨[4, 3], some 14⟩,
  ⟨[4, 3], some 16⟩,
  ⟨[4, 3], none⟩,
  ⟨[4, 4, 7], none⟩,
  ⟨[4, 4], some 0⟩,
  ⟨[4, 4], some 10⟩,
  ⟨[4, 4], some 14⟩,
  ⟨[4, 4], some 18⟩,
  ⟨[4, 4], none⟩,
  ⟨[4, 5, 10], none⟩,
  ⟨[4, 5, 2], none⟩,
  ⟨[4, 5, 3], none⟩,
  ⟨[4, 5, 7], none⟩,
  ⟨[4, 5, 8], none⟩,
  ⟨[4, 5, 9], some 16⟩,
  ⟨[4, 5], some 0⟩,
  ⟨[4, 5], some 4⟩,
  ⟨[4, 5], some 14⟩,
  ⟨[4, 5], some 16⟩,
  ⟨[4, 5], some 18⟩,
  ⟨[4, 5], none⟩,
  ⟨[4, 6, 2], none⟩,
  ⟨[4, 7, 7], none⟩
]

theorem words_rejected {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) :
    ∀ w ∈ words, ¬ M.accepts w := by
  intro w hw
  change w ∈ [⟨[4, 11, 5], none⟩, ⟨[4, 11, 7], some 0⟩, ⟨[4, 11, 9], none⟩, ⟨[4, 11], some 0⟩, ⟨[4, 11], some 2⟩, ⟨[4, 11], some 4⟩, ⟨[4, 11], some 8⟩, ⟨[4, 11], some 10⟩, ⟨[4, 11], some 12⟩, ⟨[4, 11], some 16⟩, ⟨[4, 11], some 18⟩, ⟨[4, 11], none⟩, ⟨[4, 12, 13], none⟩, ⟨[4, 12], some 16⟩, ⟨[4, 13], some 0⟩, ⟨[4, 13], some 10⟩, ⟨[4, 13], some 12⟩, ⟨[4, 13], some 14⟩, ⟨[4, 13], some 16⟩, ⟨[4, 13], some 18⟩, ⟨[4, 13], none⟩, ⟨[4, 14], some 10⟩, ⟨[4, 14], some 14⟩, ⟨[4, 14], some 16⟩, ⟨[4, 14], some 18⟩, ⟨[4, 14], none⟩, ⟨[4, 1], some 10⟩, ⟨[4, 1], some 14⟩, ⟨[4, 1], some 16⟩, ⟨[4, 1], some 18⟩, ⟨[4, 1], none⟩, ⟨[4, 2], some 0⟩, ⟨[4, 2], some 10⟩, ⟨[4, 2], some 14⟩, ⟨[4, 2], some 16⟩, ⟨[4, 2], some 18⟩, ⟨[4, 2], none⟩, ⟨[4, 3, 10], none⟩, ⟨[4, 3, 7], none⟩, ⟨[4, 3], some 0⟩, ⟨[4, 3], some 10⟩, ⟨[4, 3], some 14⟩, ⟨[4, 3], some 16⟩, ⟨[4, 3], none⟩, ⟨[4, 4, 7], none⟩, ⟨[4, 4], some 0⟩, ⟨[4, 4], some 10⟩, ⟨[4, 4], some 14⟩, ⟨[4, 4], some 18⟩, ⟨[4, 4], none⟩, ⟨[4, 5, 10], none⟩, ⟨[4, 5, 2], none⟩, ⟨[4, 5, 3], none⟩, ⟨[4, 5, 7], none⟩, ⟨[4, 5, 8], none⟩, ⟨[4, 5, 9], some 16⟩, ⟨[4, 5], some 0⟩, ⟨[4, 5], some 4⟩, ⟨[4, 5], some 14⟩, ⟨[4, 5], some 16⟩, ⟨[4, 5], some 18⟩, ⟨[4, 5], none⟩, ⟨[4, 6, 2], none⟩, ⟨[4, 7, 7], none⟩] at hw
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative022.row18.initial Agent104.DFASafety.NativeSamples.Negative022.row18.tail Agent104.DFASafety.NativeSamples.Negative022.row18_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative006.row05.initial Agent104.DFASafety.NativeSamples.Negative006.row05.tail Agent104.DFASafety.NativeSamples.Negative006.row05_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative050.row11.initial Agent104.DFASafety.NativeSamples.Negative050.row11.tail Agent104.DFASafety.NativeSamples.Negative050.row11_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative035.row22.initial Agent104.DFASafety.NativeSamples.Negative035.row22.tail Agent104.DFASafety.NativeSamples.Negative035.row22_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative035.row23.initial Agent104.DFASafety.NativeSamples.Negative035.row23.tail Agent104.DFASafety.NativeSamples.Negative035.row23_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative036.row00.initial Agent104.DFASafety.NativeSamples.Negative036.row00.tail Agent104.DFASafety.NativeSamples.Negative036.row00_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative036.row01.initial Agent104.DFASafety.NativeSamples.Negative036.row01.tail Agent104.DFASafety.NativeSamples.Negative036.row01_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative036.row02.initial Agent104.DFASafety.NativeSamples.Negative036.row02.tail Agent104.DFASafety.NativeSamples.Negative036.row02_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative036.row03.initial Agent104.DFASafety.NativeSamples.Negative036.row03.tail Agent104.DFASafety.NativeSamples.Negative036.row03_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative036.row04.initial Agent104.DFASafety.NativeSamples.Negative036.row04.tail Agent104.DFASafety.NativeSamples.Negative036.row04_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative036.row05.initial Agent104.DFASafety.NativeSamples.Negative036.row05.tail Agent104.DFASafety.NativeSamples.Negative036.row05_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative036.row06.initial Agent104.DFASafety.NativeSamples.Negative036.row06.tail Agent104.DFASafety.NativeSamples.Negative036.row06_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative051.row13.initial Agent104.DFASafety.NativeSamples.Negative051.row13.tail Agent104.DFASafety.NativeSamples.Negative051.row13_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative036.row14.initial Agent104.DFASafety.NativeSamples.Negative036.row14.tail Agent104.DFASafety.NativeSamples.Negative036.row14_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative036.row17.initial Agent104.DFASafety.NativeSamples.Negative036.row17.tail Agent104.DFASafety.NativeSamples.Negative036.row17_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative036.row20.initial Agent104.DFASafety.NativeSamples.Negative036.row20.tail Agent104.DFASafety.NativeSamples.Negative036.row20_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative025.row14.initial Agent104.DFASafety.NativeSamples.Negative025.row14.tail Agent104.DFASafety.NativeSamples.Negative025.row14_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative036.row21.initial Agent104.DFASafety.NativeSamples.Negative036.row21.tail Agent104.DFASafety.NativeSamples.Negative036.row21_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative036.row22.initial Agent104.DFASafety.NativeSamples.Negative036.row22.tail Agent104.DFASafety.NativeSamples.Negative036.row22_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative037.row00.initial Agent104.DFASafety.NativeSamples.Negative037.row00.tail Agent104.DFASafety.NativeSamples.Negative037.row00_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative037.row01.initial Agent104.DFASafety.NativeSamples.Negative037.row01.tail Agent104.DFASafety.NativeSamples.Negative037.row01_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative037.row02.initial Agent104.DFASafety.NativeSamples.Negative037.row02.tail Agent104.DFASafety.NativeSamples.Negative037.row02_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative037.row03.initial Agent104.DFASafety.NativeSamples.Negative037.row03.tail Agent104.DFASafety.NativeSamples.Negative037.row03_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative037.row04.initial Agent104.DFASafety.NativeSamples.Negative037.row04.tail Agent104.DFASafety.NativeSamples.Negative037.row04_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative037.row05.initial Agent104.DFASafety.NativeSamples.Negative037.row05.tail Agent104.DFASafety.NativeSamples.Negative037.row05_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative037.row06.initial Agent104.DFASafety.NativeSamples.Negative037.row06.tail Agent104.DFASafety.NativeSamples.Negative037.row06_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative035.row05.initial Agent104.DFASafety.NativeSamples.Negative035.row05.tail Agent104.DFASafety.NativeSamples.Negative035.row05_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative035.row07.initial Agent104.DFASafety.NativeSamples.Negative035.row07.tail Agent104.DFASafety.NativeSamples.Negative035.row07_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative035.row08.initial Agent104.DFASafety.NativeSamples.Negative035.row08.tail Agent104.DFASafety.NativeSamples.Negative035.row08_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative035.row09.initial Agent104.DFASafety.NativeSamples.Negative035.row09.tail Agent104.DFASafety.NativeSamples.Negative035.row09_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative035.row10.initial Agent104.DFASafety.NativeSamples.Negative035.row10.tail Agent104.DFASafety.NativeSamples.Negative035.row10_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative039.row03.initial Agent104.DFASafety.NativeSamples.Negative039.row03.tail Agent104.DFASafety.NativeSamples.Negative039.row03_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative039.row07.initial Agent104.DFASafety.NativeSamples.Negative039.row07.tail Agent104.DFASafety.NativeSamples.Negative039.row07_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative039.row09.initial Agent104.DFASafety.NativeSamples.Negative039.row09.tail Agent104.DFASafety.NativeSamples.Negative039.row09_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative039.row10.initial Agent104.DFASafety.NativeSamples.Negative039.row10.tail Agent104.DFASafety.NativeSamples.Negative039.row10_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative039.row11.initial Agent104.DFASafety.NativeSamples.Negative039.row11.tail Agent104.DFASafety.NativeSamples.Negative039.row11_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative039.row12.initial Agent104.DFASafety.NativeSamples.Negative039.row12.tail Agent104.DFASafety.NativeSamples.Negative039.row12_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative054.row03.initial Agent104.DFASafety.NativeSamples.Negative054.row03.tail Agent104.DFASafety.NativeSamples.Negative054.row03_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative040.row04.initial Agent104.DFASafety.NativeSamples.Negative040.row04.tail Agent104.DFASafety.NativeSamples.Negative040.row04_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative039.row16.initial Agent104.DFASafety.NativeSamples.Negative039.row16.tail Agent104.DFASafety.NativeSamples.Negative039.row16_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative039.row19.initial Agent104.DFASafety.NativeSamples.Negative039.row19.tail Agent104.DFASafety.NativeSamples.Negative039.row19_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative039.row21.initial Agent104.DFASafety.NativeSamples.Negative039.row21.tail Agent104.DFASafety.NativeSamples.Negative039.row21_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative040.row00.initial Agent104.DFASafety.NativeSamples.Negative040.row00.tail Agent104.DFASafety.NativeSamples.Negative040.row00_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative040.row01.initial Agent104.DFASafety.NativeSamples.Negative040.row01.tail Agent104.DFASafety.NativeSamples.Negative040.row01_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative040.row16.initial Agent104.DFASafety.NativeSamples.Negative040.row16.tail Agent104.DFASafety.NativeSamples.Negative040.row16_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative040.row05.initial Agent104.DFASafety.NativeSamples.Negative040.row05.tail Agent104.DFASafety.NativeSamples.Negative040.row05_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative040.row06.initial Agent104.DFASafety.NativeSamples.Negative040.row06.tail Agent104.DFASafety.NativeSamples.Negative040.row06_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative040.row08.initial Agent104.DFASafety.NativeSamples.Negative040.row08.tail Agent104.DFASafety.NativeSamples.Negative040.row08_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative040.row09.initial Agent104.DFASafety.NativeSamples.Negative040.row09.tail Agent104.DFASafety.NativeSamples.Negative040.row09_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative040.row10.initial Agent104.DFASafety.NativeSamples.Negative040.row10.tail Agent104.DFASafety.NativeSamples.Negative040.row10_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative004.row01.initial Agent104.DFASafety.NativeSamples.Negative004.row01.tail Agent104.DFASafety.NativeSamples.Negative004.row01_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative033.row11.initial Agent104.DFASafety.NativeSamples.Negative033.row11.tail Agent104.DFASafety.NativeSamples.Negative033.row11_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative004.row00.initial Agent104.DFASafety.NativeSamples.Negative004.row00.tail Agent104.DFASafety.NativeSamples.Negative004.row00_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative041.row03.initial Agent104.DFASafety.NativeSamples.Negative041.row03.tail Agent104.DFASafety.NativeSamples.Negative041.row03_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative041.row04.initial Agent104.DFASafety.NativeSamples.Negative041.row04.tail Agent104.DFASafety.NativeSamples.Negative041.row04_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative030.row08.initial Agent104.DFASafety.NativeSamples.Negative030.row08.tail Agent104.DFASafety.NativeSamples.Negative030.row08_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative040.row17.initial Agent104.DFASafety.NativeSamples.Negative040.row17.tail Agent104.DFASafety.NativeSamples.Negative040.row17_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative040.row18.initial Agent104.DFASafety.NativeSamples.Negative040.row18.tail Agent104.DFASafety.NativeSamples.Negative040.row18_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative040.row21.initial Agent104.DFASafety.NativeSamples.Negative040.row21.tail Agent104.DFASafety.NativeSamples.Negative040.row21_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative041.row00.initial Agent104.DFASafety.NativeSamples.Negative041.row00.tail Agent104.DFASafety.NativeSamples.Negative041.row00_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative041.row01.initial Agent104.DFASafety.NativeSamples.Negative041.row01.tail Agent104.DFASafety.NativeSamples.Negative041.row01_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative041.row02.initial Agent104.DFASafety.NativeSamples.Negative041.row02.tail Agent104.DFASafety.NativeSamples.Negative041.row02_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative041.row13.initial Agent104.DFASafety.NativeSamples.Negative041.row13.tail Agent104.DFASafety.NativeSamples.Negative041.row13_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative042.row07.initial Agent104.DFASafety.NativeSamples.Negative042.row07.tail Agent104.DFASafety.NativeSamples.Negative042.row07_checked
  cases hw

theorem word_index_mem : ∀ j : Fin 64, wordAt (512 + j.val) ∈ words := by
  decide +kernel

#print axioms words_rejected
#print axioms word_index_mem
end Agent104.DFASafety.Native22CoreFacts.Base.Part08
