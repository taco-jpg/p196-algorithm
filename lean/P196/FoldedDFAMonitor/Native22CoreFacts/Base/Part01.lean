import P196.FoldedDFAMonitor.Native22CoreFacts.Data
import P196.FoldedDFAMonitor.NativeContinuation.Core
import P196.FoldedDFAMonitor.NativeSamples.Negative001
import P196.FoldedDFAMonitor.NativeSamples.Negative007
import P196.FoldedDFAMonitor.NativeSamples.Negative008
import P196.FoldedDFAMonitor.NativeSamples.Negative009
import P196.FoldedDFAMonitor.NativeSamples.Negative010
import P196.FoldedDFAMonitor.NativeSamples.Negative021
import P196.FoldedDFAMonitor.NativeSamples.Negative026
import P196.FoldedDFAMonitor.NativeSamples.Negative036
import P196.FoldedDFAMonitor.NativeSamples.Negative037
import P196.FoldedDFAMonitor.NativeSamples.Negative045
import P196.FoldedDFAMonitor.NativeSamples.Negative047
import P196.FoldedDFAMonitor.TwentyStateLowerBound.Checks

namespace Agent104.DFASafety.Native22CoreFacts.Base.Part01
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def words : List Word := [
  ⟨[1, 1], some 14⟩,
  ⟨[1, 1], some 16⟩,
  ⟨[1, 1], some 18⟩,
  ⟨[1, 1], none⟩,
  ⟨[1, 2, 1], none⟩,
  ⟨[1, 2, 2], some 0⟩,
  ⟨[1, 2, 2], none⟩,
  ⟨[1, 2, 3], none⟩,
  ⟨[1, 2, 4, 5], none⟩,
  ⟨[1, 2, 7], none⟩,
  ⟨[1, 2, 8], none⟩,
  ⟨[1, 2], some 0⟩,
  ⟨[1, 2], some 2⟩,
  ⟨[1, 2], some 4⟩,
  ⟨[1, 2], some 10⟩,
  ⟨[1, 2], some 12⟩,
  ⟨[1, 2], some 14⟩,
  ⟨[1, 2], some 16⟩,
  ⟨[1, 2], some 18⟩,
  ⟨[1, 2], none⟩,
  ⟨[1, 3, 2], none⟩,
  ⟨[1, 3, 3], none⟩,
  ⟨[1, 3, 5], none⟩,
  ⟨[1, 3, 7], none⟩,
  ⟨[1, 3, 9], none⟩,
  ⟨[1, 3], some 0⟩,
  ⟨[1, 3], some 4⟩,
  ⟨[1, 3], some 10⟩,
  ⟨[1, 3], some 14⟩,
  ⟨[1, 3], some 16⟩,
  ⟨[1, 3], some 18⟩,
  ⟨[1, 3], none⟩,
  ⟨[1, 4, 10], none⟩,
  ⟨[1, 4, 5], some 4⟩,
  ⟨[1, 4, 7], none⟩,
  ⟨[1, 4], some 0⟩,
  ⟨[1, 4], some 4⟩,
  ⟨[1, 4], some 6⟩,
  ⟨[1, 4], some 10⟩,
  ⟨[1, 4], some 14⟩,
  ⟨[1, 4], some 16⟩,
  ⟨[1, 4], some 18⟩,
  ⟨[1, 4], none⟩,
  ⟨[1, 5, 11], some 14⟩,
  ⟨[1, 5, 11], none⟩,
  ⟨[1, 5, 4], none⟩,
  ⟨[1, 5, 5], none⟩,
  ⟨[1, 5, 7], some 0⟩,
  ⟨[1, 5, 7], some 6⟩,
  ⟨[1, 5, 7], none⟩,
  ⟨[1, 5, 9], some 10⟩,
  ⟨[1, 5], some 0⟩,
  ⟨[1, 5], some 10⟩,
  ⟨[1, 5], some 14⟩,
  ⟨[1, 5], some 16⟩,
  ⟨[1, 5], some 18⟩,
  ⟨[1, 5], none⟩,
  ⟨[1, 6, 10], none⟩,
  ⟨[1, 6, 12], none⟩,
  ⟨[1, 6, 13], none⟩,
  ⟨[1, 6, 5], none⟩,
  ⟨[1, 6, 6, 9], none⟩,
  ⟨[1, 6, 7], none⟩,
  ⟨[1, 6], some 0⟩
]

theorem words_rejected {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) :
    ∀ w ∈ words, ¬ M.accepts w := by
  intro w hw
  change w ∈ [⟨[1, 1], some 14⟩, ⟨[1, 1], some 16⟩, ⟨[1, 1], some 18⟩, ⟨[1, 1], none⟩, ⟨[1, 2, 1], none⟩, ⟨[1, 2, 2], some 0⟩, ⟨[1, 2, 2], none⟩, ⟨[1, 2, 3], none⟩, ⟨[1, 2, 4, 5], none⟩, ⟨[1, 2, 7], none⟩, ⟨[1, 2, 8], none⟩, ⟨[1, 2], some 0⟩, ⟨[1, 2], some 2⟩, ⟨[1, 2], some 4⟩, ⟨[1, 2], some 10⟩, ⟨[1, 2], some 12⟩, ⟨[1, 2], some 14⟩, ⟨[1, 2], some 16⟩, ⟨[1, 2], some 18⟩, ⟨[1, 2], none⟩, ⟨[1, 3, 2], none⟩, ⟨[1, 3, 3], none⟩, ⟨[1, 3, 5], none⟩, ⟨[1, 3, 7], none⟩, ⟨[1, 3, 9], none⟩, ⟨[1, 3], some 0⟩, ⟨[1, 3], some 4⟩, ⟨[1, 3], some 10⟩, ⟨[1, 3], some 14⟩, ⟨[1, 3], some 16⟩, ⟨[1, 3], some 18⟩, ⟨[1, 3], none⟩, ⟨[1, 4, 10], none⟩, ⟨[1, 4, 5], some 4⟩, ⟨[1, 4, 7], none⟩, ⟨[1, 4], some 0⟩, ⟨[1, 4], some 4⟩, ⟨[1, 4], some 6⟩, ⟨[1, 4], some 10⟩, ⟨[1, 4], some 14⟩, ⟨[1, 4], some 16⟩, ⟨[1, 4], some 18⟩, ⟨[1, 4], none⟩, ⟨[1, 5, 11], some 14⟩, ⟨[1, 5, 11], none⟩, ⟨[1, 5, 4], none⟩, ⟨[1, 5, 5], none⟩, ⟨[1, 5, 7], some 0⟩, ⟨[1, 5, 7], some 6⟩, ⟨[1, 5, 7], none⟩, ⟨[1, 5, 9], some 10⟩, ⟨[1, 5], some 0⟩, ⟨[1, 5], some 10⟩, ⟨[1, 5], some 14⟩, ⟨[1, 5], some 16⟩, ⟨[1, 5], some 18⟩, ⟨[1, 5], none⟩, ⟨[1, 6, 10], none⟩, ⟨[1, 6, 12], none⟩, ⟨[1, 6, 13], none⟩, ⟨[1, 6, 5], none⟩, ⟨[1, 6, 6, 9], none⟩, ⟨[1, 6, 7], none⟩, ⟨[1, 6], some 0⟩] at hw
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative001.row19.initial Agent104.DFASafety.NativeSamples.Negative001.row19.tail Agent104.DFASafety.NativeSamples.Negative001.row19_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative001.row20.initial Agent104.DFASafety.NativeSamples.Negative001.row20.tail Agent104.DFASafety.NativeSamples.Negative001.row20_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative001.row21.initial Agent104.DFASafety.NativeSamples.Negative001.row21.tail Agent104.DFASafety.NativeSamples.Negative001.row21_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative001.row22.initial Agent104.DFASafety.NativeSamples.Negative001.row22.tail Agent104.DFASafety.NativeSamples.Negative001.row22_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative007.row14.initial Agent104.DFASafety.NativeSamples.Negative007.row14.tail Agent104.DFASafety.NativeSamples.Negative007.row14_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative007.row15.initial Agent104.DFASafety.NativeSamples.Negative007.row15.tail Agent104.DFASafety.NativeSamples.Negative007.row15_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative007.row16.initial Agent104.DFASafety.NativeSamples.Negative007.row16.tail Agent104.DFASafety.NativeSamples.Negative007.row16_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative007.row18.initial Agent104.DFASafety.NativeSamples.Negative007.row18.tail Agent104.DFASafety.NativeSamples.Negative007.row18_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative036.row14.initial Agent104.DFASafety.NativeSamples.Negative036.row14.tail Agent104.DFASafety.NativeSamples.Negative036.row14_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative007.row21.initial Agent104.DFASafety.NativeSamples.Negative007.row21.tail Agent104.DFASafety.NativeSamples.Negative007.row21_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative021.row07.initial Agent104.DFASafety.NativeSamples.Negative021.row07.tail Agent104.DFASafety.NativeSamples.Negative021.row07_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative007.row02.initial Agent104.DFASafety.NativeSamples.Negative007.row02.tail Agent104.DFASafety.NativeSamples.Negative007.row02_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      (Agent104.DFASafety.TwentyStateLowerBound.certificate.negative ⟨38, by decide⟩).initial (Agent104.DFASafety.TwentyStateLowerBound.certificate.negative ⟨38, by decide⟩).tail (Agent104.DFASafety.TwentyStateLowerBound.negative_transitions_checked ⟨38, by decide⟩) _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative007.row03.initial Agent104.DFASafety.NativeSamples.Negative007.row03.tail Agent104.DFASafety.NativeSamples.Negative007.row03_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative007.row06.initial Agent104.DFASafety.NativeSamples.Negative007.row06.tail Agent104.DFASafety.NativeSamples.Negative007.row06_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative007.row07.initial Agent104.DFASafety.NativeSamples.Negative007.row07.tail Agent104.DFASafety.NativeSamples.Negative007.row07_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative007.row08.initial Agent104.DFASafety.NativeSamples.Negative007.row08.tail Agent104.DFASafety.NativeSamples.Negative007.row08_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative007.row09.initial Agent104.DFASafety.NativeSamples.Negative007.row09.tail Agent104.DFASafety.NativeSamples.Negative007.row09_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative007.row10.initial Agent104.DFASafety.NativeSamples.Negative007.row10.tail Agent104.DFASafety.NativeSamples.Negative007.row10_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative007.row11.initial Agent104.DFASafety.NativeSamples.Negative007.row11.tail Agent104.DFASafety.NativeSamples.Negative007.row11_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative008.row08.initial Agent104.DFASafety.NativeSamples.Negative008.row08.tail Agent104.DFASafety.NativeSamples.Negative008.row08_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative008.row10.initial Agent104.DFASafety.NativeSamples.Negative008.row10.tail Agent104.DFASafety.NativeSamples.Negative008.row10_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative008.row13.initial Agent104.DFASafety.NativeSamples.Negative008.row13.tail Agent104.DFASafety.NativeSamples.Negative008.row13_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative008.row17.initial Agent104.DFASafety.NativeSamples.Negative008.row17.tail Agent104.DFASafety.NativeSamples.Negative008.row17_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative047.row00.initial Agent104.DFASafety.NativeSamples.Negative047.row00.tail Agent104.DFASafety.NativeSamples.Negative047.row00_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative007.row22.initial Agent104.DFASafety.NativeSamples.Negative007.row22.tail Agent104.DFASafety.NativeSamples.Negative007.row22_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative008.row00.initial Agent104.DFASafety.NativeSamples.Negative008.row00.tail Agent104.DFASafety.NativeSamples.Negative008.row00_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative008.row02.initial Agent104.DFASafety.NativeSamples.Negative008.row02.tail Agent104.DFASafety.NativeSamples.Negative008.row02_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative008.row03.initial Agent104.DFASafety.NativeSamples.Negative008.row03.tail Agent104.DFASafety.NativeSamples.Negative008.row03_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative008.row04.initial Agent104.DFASafety.NativeSamples.Negative008.row04.tail Agent104.DFASafety.NativeSamples.Negative008.row04_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative008.row05.initial Agent104.DFASafety.NativeSamples.Negative008.row05.tail Agent104.DFASafety.NativeSamples.Negative008.row05_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative008.row06.initial Agent104.DFASafety.NativeSamples.Negative008.row06.tail Agent104.DFASafety.NativeSamples.Negative008.row06_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative021.row11.initial Agent104.DFASafety.NativeSamples.Negative021.row11.tail Agent104.DFASafety.NativeSamples.Negative021.row11_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      (Agent104.DFASafety.TwentyStateLowerBound.certificate.negative ⟨22, by decide⟩).initial (Agent104.DFASafety.TwentyStateLowerBound.certificate.negative ⟨22, by decide⟩).tail (Agent104.DFASafety.TwentyStateLowerBound.negative_transitions_checked ⟨22, by decide⟩) _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative009.row10.initial Agent104.DFASafety.NativeSamples.Negative009.row10.tail Agent104.DFASafety.NativeSamples.Negative009.row10_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative008.row18.initial Agent104.DFASafety.NativeSamples.Negative008.row18.tail Agent104.DFASafety.NativeSamples.Negative008.row18_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative008.row20.initial Agent104.DFASafety.NativeSamples.Negative008.row20.tail Agent104.DFASafety.NativeSamples.Negative008.row20_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative008.row21.initial Agent104.DFASafety.NativeSamples.Negative008.row21.tail Agent104.DFASafety.NativeSamples.Negative008.row21_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative008.row22.initial Agent104.DFASafety.NativeSamples.Negative008.row22.tail Agent104.DFASafety.NativeSamples.Negative008.row22_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative009.row00.initial Agent104.DFASafety.NativeSamples.Negative009.row00.tail Agent104.DFASafety.NativeSamples.Negative009.row00_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative009.row01.initial Agent104.DFASafety.NativeSamples.Negative009.row01.tail Agent104.DFASafety.NativeSamples.Negative009.row01_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative009.row02.initial Agent104.DFASafety.NativeSamples.Negative009.row02.tail Agent104.DFASafety.NativeSamples.Negative009.row02_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative009.row03.initial Agent104.DFASafety.NativeSamples.Negative009.row03.tail Agent104.DFASafety.NativeSamples.Negative009.row03_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative026.row09.initial Agent104.DFASafety.NativeSamples.Negative026.row09.tail Agent104.DFASafety.NativeSamples.Negative026.row09_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative010.row09.initial Agent104.DFASafety.NativeSamples.Negative010.row09.tail Agent104.DFASafety.NativeSamples.Negative010.row09_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative010.row08.initial Agent104.DFASafety.NativeSamples.Negative010.row08.tail Agent104.DFASafety.NativeSamples.Negative010.row08_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative010.row00.initial Agent104.DFASafety.NativeSamples.Negative010.row00.tail Agent104.DFASafety.NativeSamples.Negative010.row00_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative010.row01.initial Agent104.DFASafety.NativeSamples.Negative010.row01.tail Agent104.DFASafety.NativeSamples.Negative010.row01_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative009.row16.initial Agent104.DFASafety.NativeSamples.Negative009.row16.tail Agent104.DFASafety.NativeSamples.Negative009.row16_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative010.row02.initial Agent104.DFASafety.NativeSamples.Negative010.row02.tail Agent104.DFASafety.NativeSamples.Negative010.row02_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative026.row11.initial Agent104.DFASafety.NativeSamples.Negative026.row11.tail Agent104.DFASafety.NativeSamples.Negative026.row11_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative009.row12.initial Agent104.DFASafety.NativeSamples.Negative009.row12.tail Agent104.DFASafety.NativeSamples.Negative009.row12_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative009.row15.initial Agent104.DFASafety.NativeSamples.Negative009.row15.tail Agent104.DFASafety.NativeSamples.Negative009.row15_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative009.row16.initial Agent104.DFASafety.NativeSamples.Negative009.row16.tail Agent104.DFASafety.NativeSamples.Negative009.row16_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative009.row17.initial Agent104.DFASafety.NativeSamples.Negative009.row17.tail Agent104.DFASafety.NativeSamples.Negative009.row17_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative009.row18.initial Agent104.DFASafety.NativeSamples.Negative009.row18.tail Agent104.DFASafety.NativeSamples.Negative009.row18_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative009.row19.initial Agent104.DFASafety.NativeSamples.Negative009.row19.tail Agent104.DFASafety.NativeSamples.Negative009.row19_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      (Agent104.DFASafety.TwentyStateLowerBound.certificate.negative ⟨69, by decide⟩).initial (Agent104.DFASafety.TwentyStateLowerBound.certificate.negative ⟨69, by decide⟩).tail (Agent104.DFASafety.TwentyStateLowerBound.negative_transitions_checked ⟨69, by decide⟩) _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative009.row16.initial Agent104.DFASafety.NativeSamples.Negative009.row16.tail Agent104.DFASafety.NativeSamples.Negative009.row16_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative021.row15.initial Agent104.DFASafety.NativeSamples.Negative021.row15.tail Agent104.DFASafety.NativeSamples.Negative021.row15_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative045.row20.initial Agent104.DFASafety.NativeSamples.Negative045.row20.tail Agent104.DFASafety.NativeSamples.Negative045.row20_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative037.row00.initial Agent104.DFASafety.NativeSamples.Negative037.row00.tail Agent104.DFASafety.NativeSamples.Negative037.row00_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative010.row13.initial Agent104.DFASafety.NativeSamples.Negative010.row13.tail Agent104.DFASafety.NativeSamples.Negative010.row13_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative010.row03.initial Agent104.DFASafety.NativeSamples.Negative010.row03.tail Agent104.DFASafety.NativeSamples.Negative010.row03_checked
  cases hw

theorem word_index_mem : ∀ j : Fin 64, wordAt (64 + j.val) ∈ words := by
  decide +kernel

#print axioms words_rejected
#print axioms word_index_mem
end Agent104.DFASafety.Native22CoreFacts.Base.Part01
