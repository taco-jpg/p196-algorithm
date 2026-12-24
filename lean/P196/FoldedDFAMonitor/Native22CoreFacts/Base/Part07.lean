import P196.FoldedDFAMonitor.Native22CoreFacts.Data
import P196.FoldedDFAMonitor.NativeContinuation.Core
import P196.FoldedDFAMonitor.NativeSamples.Negative004
import P196.FoldedDFAMonitor.NativeSamples.Negative005
import P196.FoldedDFAMonitor.NativeSamples.Negative009
import P196.FoldedDFAMonitor.NativeSamples.Negative022
import P196.FoldedDFAMonitor.NativeSamples.Negative026
import P196.FoldedDFAMonitor.NativeSamples.Negative027
import P196.FoldedDFAMonitor.NativeSamples.Negative028
import P196.FoldedDFAMonitor.NativeSamples.Negative029
import P196.FoldedDFAMonitor.NativeSamples.Negative031
import P196.FoldedDFAMonitor.NativeSamples.Negative032
import P196.FoldedDFAMonitor.NativeSamples.Negative033
import P196.FoldedDFAMonitor.NativeSamples.Negative034
import P196.FoldedDFAMonitor.NativeSamples.Negative035
import P196.FoldedDFAMonitor.NativeSamples.Negative036
import P196.FoldedDFAMonitor.NativeSamples.Negative045
import P196.FoldedDFAMonitor.NativeSamples.Negative049
import P196.FoldedDFAMonitor.NativeSamples.Negative051
import P196.FoldedDFAMonitor.NativeSamples.Negative052
import P196.FoldedDFAMonitor.NativeSamples.Negative057
import P196.FoldedDFAMonitor.NativeSamples.Negative065
import P196.FoldedDFAMonitor.NativeSamples.Negative066
import P196.FoldedDFAMonitor.TwentyOneStateLowerBound.NegativeParts.Part01

namespace Agent104.DFASafety.Native22CoreFacts.Base.Part07
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def words : List Word := [
  ⟨[2, 7], none⟩,
  ⟨[2, 8, 8], none⟩,
  ⟨[2, 9], some 14⟩,
  ⟨[2, 9], some 16⟩,
  ⟨[2, 9], some 18⟩,
  ⟨[2], some 0⟩,
  ⟨[2], some 2⟩,
  ⟨[2], some 10⟩,
  ⟨[2], some 12⟩,
  ⟨[2], some 14⟩,
  ⟨[2], some 16⟩,
  ⟨[2], some 18⟩,
  ⟨[2], none⟩,
  ⟨[3, 10], some 0⟩,
  ⟨[3, 10], some 10⟩,
  ⟨[3, 10], some 14⟩,
  ⟨[3, 10], none⟩,
  ⟨[3, 11], some 14⟩,
  ⟨[3, 13], none⟩,
  ⟨[3, 14], some 14⟩,
  ⟨[3, 2, 10], none⟩,
  ⟨[3, 3], some 10⟩,
  ⟨[3, 4], some 2⟩,
  ⟨[3, 5, 7], none⟩,
  ⟨[3, 6, 10], none⟩,
  ⟨[3, 6], some 2⟩,
  ⟨[3, 6], some 12⟩,
  ⟨[3, 7], some 18⟩,
  ⟨[3, 8, 5], none⟩,
  ⟨[3, 8], some 10⟩,
  ⟨[3, 9, 0], some 10⟩,
  ⟨[3, 9, 13], some 14⟩,
  ⟨[3, 9, 13], none⟩,
  ⟨[3, 9, 7], none⟩,
  ⟨[3, 9], some 10⟩,
  ⟨[3, 9], some 14⟩,
  ⟨[3, 9], some 16⟩,
  ⟨[3, 9], some 18⟩,
  ⟨[3], some 0⟩,
  ⟨[3], some 4⟩,
  ⟨[3], some 10⟩,
  ⟨[3], some 14⟩,
  ⟨[3], some 16⟩,
  ⟨[3], some 18⟩,
  ⟨[3], none⟩,
  ⟨[4, 0], some 0⟩,
  ⟨[4, 0], some 10⟩,
  ⟨[4, 0], some 14⟩,
  ⟨[4, 0], some 16⟩,
  ⟨[4, 0], some 18⟩,
  ⟨[4, 0], none⟩,
  ⟨[4, 1, 1], none⟩,
  ⟨[4, 10], some 0⟩,
  ⟨[4, 10], some 10⟩,
  ⟨[4, 10], some 16⟩,
  ⟨[4, 10], some 18⟩,
  ⟨[4, 10], none⟩,
  ⟨[4, 11, 10], none⟩,
  ⟨[4, 11, 13], some 12⟩,
  ⟨[4, 11, 13], none⟩,
  ⟨[4, 11, 14], some 14⟩,
  ⟨[4, 11, 2], none⟩,
  ⟨[4, 11, 3], some 10⟩,
  ⟨[4, 11, 3], some 14⟩
]

theorem words_rejected {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) :
    ∀ w ∈ words, ¬ M.accepts w := by
  intro w hw
  change w ∈ [⟨[2, 7], none⟩, ⟨[2, 8, 8], none⟩, ⟨[2, 9], some 14⟩, ⟨[2, 9], some 16⟩, ⟨[2, 9], some 18⟩, ⟨[2], some 0⟩, ⟨[2], some 2⟩, ⟨[2], some 10⟩, ⟨[2], some 12⟩, ⟨[2], some 14⟩, ⟨[2], some 16⟩, ⟨[2], some 18⟩, ⟨[2], none⟩, ⟨[3, 10], some 0⟩, ⟨[3, 10], some 10⟩, ⟨[3, 10], some 14⟩, ⟨[3, 10], none⟩, ⟨[3, 11], some 14⟩, ⟨[3, 13], none⟩, ⟨[3, 14], some 14⟩, ⟨[3, 2, 10], none⟩, ⟨[3, 3], some 10⟩, ⟨[3, 4], some 2⟩, ⟨[3, 5, 7], none⟩, ⟨[3, 6, 10], none⟩, ⟨[3, 6], some 2⟩, ⟨[3, 6], some 12⟩, ⟨[3, 7], some 18⟩, ⟨[3, 8, 5], none⟩, ⟨[3, 8], some 10⟩, ⟨[3, 9, 0], some 10⟩, ⟨[3, 9, 13], some 14⟩, ⟨[3, 9, 13], none⟩, ⟨[3, 9, 7], none⟩, ⟨[3, 9], some 10⟩, ⟨[3, 9], some 14⟩, ⟨[3, 9], some 16⟩, ⟨[3, 9], some 18⟩, ⟨[3], some 0⟩, ⟨[3], some 4⟩, ⟨[3], some 10⟩, ⟨[3], some 14⟩, ⟨[3], some 16⟩, ⟨[3], some 18⟩, ⟨[3], none⟩, ⟨[4, 0], some 0⟩, ⟨[4, 0], some 10⟩, ⟨[4, 0], some 14⟩, ⟨[4, 0], some 16⟩, ⟨[4, 0], some 18⟩, ⟨[4, 0], none⟩, ⟨[4, 1, 1], none⟩, ⟨[4, 10], some 0⟩, ⟨[4, 10], some 10⟩, ⟨[4, 10], some 16⟩, ⟨[4, 10], some 18⟩, ⟨[4, 10], none⟩, ⟨[4, 11, 10], none⟩, ⟨[4, 11, 13], some 12⟩, ⟨[4, 11, 13], none⟩, ⟨[4, 11, 14], some 14⟩, ⟨[4, 11, 2], none⟩, ⟨[4, 11, 3], some 10⟩, ⟨[4, 11, 3], some 14⟩] at hw
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative026.row05.initial Agent104.DFASafety.NativeSamples.Negative026.row05.tail Agent104.DFASafety.NativeSamples.Negative026.row05_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative045.row15.initial Agent104.DFASafety.NativeSamples.Negative045.row15.tail Agent104.DFASafety.NativeSamples.Negative045.row15_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative026.row19.initial Agent104.DFASafety.NativeSamples.Negative026.row19.tail Agent104.DFASafety.NativeSamples.Negative026.row19_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative009.row02.initial Agent104.DFASafety.NativeSamples.Negative009.row02.tail Agent104.DFASafety.NativeSamples.Negative009.row02_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative026.row20.initial Agent104.DFASafety.NativeSamples.Negative026.row20.tail Agent104.DFASafety.NativeSamples.Negative026.row20_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative026.row23.initial Agent104.DFASafety.NativeSamples.Negative026.row23.tail Agent104.DFASafety.NativeSamples.Negative026.row23_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative027.row00.initial Agent104.DFASafety.NativeSamples.Negative027.row00.tail Agent104.DFASafety.NativeSamples.Negative027.row00_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative027.row04.initial Agent104.DFASafety.NativeSamples.Negative027.row04.tail Agent104.DFASafety.NativeSamples.Negative027.row04_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative027.row05.initial Agent104.DFASafety.NativeSamples.Negative027.row05.tail Agent104.DFASafety.NativeSamples.Negative027.row05_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative027.row06.initial Agent104.DFASafety.NativeSamples.Negative027.row06.tail Agent104.DFASafety.NativeSamples.Negative027.row06_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative027.row07.initial Agent104.DFASafety.NativeSamples.Negative027.row07.tail Agent104.DFASafety.NativeSamples.Negative027.row07_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative027.row08.initial Agent104.DFASafety.NativeSamples.Negative027.row08.tail Agent104.DFASafety.NativeSamples.Negative027.row08_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative027.row09.initial Agent104.DFASafety.NativeSamples.Negative027.row09.tail Agent104.DFASafety.NativeSamples.Negative027.row09_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative028.row05.initial Agent104.DFASafety.NativeSamples.Negative028.row05.tail Agent104.DFASafety.NativeSamples.Negative028.row05_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative028.row07.initial Agent104.DFASafety.NativeSamples.Negative028.row07.tail Agent104.DFASafety.NativeSamples.Negative028.row07_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative028.row08.initial Agent104.DFASafety.NativeSamples.Negative028.row08.tail Agent104.DFASafety.NativeSamples.Negative028.row08_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative028.row09.initial Agent104.DFASafety.NativeSamples.Negative028.row09.tail Agent104.DFASafety.NativeSamples.Negative028.row09_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative028.row16.initial Agent104.DFASafety.NativeSamples.Negative028.row16.tail Agent104.DFASafety.NativeSamples.Negative028.row16_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative029.row09.initial Agent104.DFASafety.NativeSamples.Negative029.row09.tail Agent104.DFASafety.NativeSamples.Negative029.row09_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative029.row13.initial Agent104.DFASafety.NativeSamples.Negative029.row13.tail Agent104.DFASafety.NativeSamples.Negative029.row13_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative052.row18.initial Agent104.DFASafety.NativeSamples.Negative052.row18.tail Agent104.DFASafety.NativeSamples.Negative052.row18_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative031.row12.initial Agent104.DFASafety.NativeSamples.Negative031.row12.tail Agent104.DFASafety.NativeSamples.Negative031.row12_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative031.row19.initial Agent104.DFASafety.NativeSamples.Negative031.row19.tail Agent104.DFASafety.NativeSamples.Negative031.row19_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative032.row22.initial Agent104.DFASafety.NativeSamples.Negative032.row22.tail Agent104.DFASafety.NativeSamples.Negative032.row22_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative049.row08.initial Agent104.DFASafety.NativeSamples.Negative049.row08.tail Agent104.DFASafety.NativeSamples.Negative049.row08_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative033.row00.initial Agent104.DFASafety.NativeSamples.Negative033.row00.tail Agent104.DFASafety.NativeSamples.Negative033.row00_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative033.row04.initial Agent104.DFASafety.NativeSamples.Negative033.row04.tail Agent104.DFASafety.NativeSamples.Negative033.row04_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative033.row14.initial Agent104.DFASafety.NativeSamples.Negative033.row14.tail Agent104.DFASafety.NativeSamples.Negative033.row14_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative051.row19.initial Agent104.DFASafety.NativeSamples.Negative051.row19.tail Agent104.DFASafety.NativeSamples.Negative051.row19_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative033.row21.initial Agent104.DFASafety.NativeSamples.Negative033.row21.tail Agent104.DFASafety.NativeSamples.Negative033.row21_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative065.row13.initial Agent104.DFASafety.NativeSamples.Negative065.row13.tail Agent104.DFASafety.NativeSamples.Negative065.row13_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative066.row00.initial Agent104.DFASafety.NativeSamples.Negative066.row00.tail Agent104.DFASafety.NativeSamples.Negative066.row00_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative022.row07.initial Agent104.DFASafety.NativeSamples.Negative022.row07.tail Agent104.DFASafety.NativeSamples.Negative022.row07_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative034.row05.initial Agent104.DFASafety.NativeSamples.Negative034.row05.tail Agent104.DFASafety.NativeSamples.Negative034.row05_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative034.row02.initial Agent104.DFASafety.NativeSamples.Negative034.row02.tail Agent104.DFASafety.NativeSamples.Negative034.row02_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative004.row10.initial Agent104.DFASafety.NativeSamples.Negative004.row10.tail Agent104.DFASafety.NativeSamples.Negative004.row10_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative034.row03.initial Agent104.DFASafety.NativeSamples.Negative034.row03.tail Agent104.DFASafety.NativeSamples.Negative034.row03_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative004.row11.initial Agent104.DFASafety.NativeSamples.Negative004.row11.tail Agent104.DFASafety.NativeSamples.Negative004.row11_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative034.row06.initial Agent104.DFASafety.NativeSamples.Negative034.row06.tail Agent104.DFASafety.NativeSamples.Negative034.row06_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative034.row08.initial Agent104.DFASafety.NativeSamples.Negative034.row08.tail Agent104.DFASafety.NativeSamples.Negative034.row08_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative034.row11.initial Agent104.DFASafety.NativeSamples.Negative034.row11.tail Agent104.DFASafety.NativeSamples.Negative034.row11_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative034.row13.initial Agent104.DFASafety.NativeSamples.Negative034.row13.tail Agent104.DFASafety.NativeSamples.Negative034.row13_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative034.row14.initial Agent104.DFASafety.NativeSamples.Negative034.row14.tail Agent104.DFASafety.NativeSamples.Negative034.row14_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative034.row15.initial Agent104.DFASafety.NativeSamples.Negative034.row15.tail Agent104.DFASafety.NativeSamples.Negative034.row15_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative034.row16.initial Agent104.DFASafety.NativeSamples.Negative034.row16.tail Agent104.DFASafety.NativeSamples.Negative034.row16_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative034.row17.initial Agent104.DFASafety.NativeSamples.Negative034.row17.tail Agent104.DFASafety.NativeSamples.Negative034.row17_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative034.row21.initial Agent104.DFASafety.NativeSamples.Negative034.row21.tail Agent104.DFASafety.NativeSamples.Negative034.row21_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative034.row22.initial Agent104.DFASafety.NativeSamples.Negative034.row22.tail Agent104.DFASafety.NativeSamples.Negative034.row22_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative034.row23.initial Agent104.DFASafety.NativeSamples.Negative034.row23.tail Agent104.DFASafety.NativeSamples.Negative034.row23_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative035.row00.initial Agent104.DFASafety.NativeSamples.Negative035.row00.tail Agent104.DFASafety.NativeSamples.Negative035.row00_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative035.row01.initial Agent104.DFASafety.NativeSamples.Negative035.row01.tail Agent104.DFASafety.NativeSamples.Negative035.row01_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative035.row12.initial Agent104.DFASafety.NativeSamples.Negative035.row12.tail Agent104.DFASafety.NativeSamples.Negative035.row12_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative035.row15.initial Agent104.DFASafety.NativeSamples.Negative035.row15.tail Agent104.DFASafety.NativeSamples.Negative035.row15_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative035.row18.initial Agent104.DFASafety.NativeSamples.Negative035.row18.tail Agent104.DFASafety.NativeSamples.Negative035.row18_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative035.row19.initial Agent104.DFASafety.NativeSamples.Negative035.row19.tail Agent104.DFASafety.NativeSamples.Negative035.row19_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative035.row20.initial Agent104.DFASafety.NativeSamples.Negative035.row20.tail Agent104.DFASafety.NativeSamples.Negative035.row20_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative035.row21.initial Agent104.DFASafety.NativeSamples.Negative035.row21.tail Agent104.DFASafety.NativeSamples.Negative035.row21_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative036.row07.initial Agent104.DFASafety.NativeSamples.Negative036.row07.tail Agent104.DFASafety.NativeSamples.Negative036.row07_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative057.row10.initial Agent104.DFASafety.NativeSamples.Negative057.row10.tail Agent104.DFASafety.NativeSamples.Negative057.row10_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative033.row05.initial Agent104.DFASafety.NativeSamples.Negative033.row05.tail Agent104.DFASafety.NativeSamples.Negative033.row05_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part01.row23.initial Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part01.row23.tail Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part01.row23_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part01.row19.initial Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part01.row19.tail Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part01.row19_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part01.row28.initial Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part01.row28.tail Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part01.row28_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative005.row08.initial Agent104.DFASafety.NativeSamples.Negative005.row08.tail Agent104.DFASafety.NativeSamples.Negative005.row08_checked _ (by decide +kernel)
  cases hw

theorem word_index_mem : ∀ j : Fin 64, wordAt (448 + j.val) ∈ words := by
  decide +kernel

#print axioms words_rejected
#print axioms word_index_mem
end Agent104.DFASafety.Native22CoreFacts.Base.Part07
