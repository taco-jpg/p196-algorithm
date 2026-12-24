import P196.FoldedDFAMonitor.Native22CoreFacts.Data
import P196.FoldedDFAMonitor.NativeContinuation.Core
import P196.FoldedDFAMonitor.NativeSamples.Negative005
import P196.FoldedDFAMonitor.NativeSamples.Negative010
import P196.FoldedDFAMonitor.NativeSamples.Negative011
import P196.FoldedDFAMonitor.NativeSamples.Negative012
import P196.FoldedDFAMonitor.NativeSamples.Negative013
import P196.FoldedDFAMonitor.NativeSamples.Negative017
import P196.FoldedDFAMonitor.NativeSamples.Negative018
import P196.FoldedDFAMonitor.NativeSamples.Negative019
import P196.FoldedDFAMonitor.NativeSamples.Negative020
import P196.FoldedDFAMonitor.NativeSamples.Negative021
import P196.FoldedDFAMonitor.NativeSamples.Negative022
import P196.FoldedDFAMonitor.NativeSamples.Negative023
import P196.FoldedDFAMonitor.NativeSamples.Negative035
import P196.FoldedDFAMonitor.NativeSamples.Negative036
import P196.FoldedDFAMonitor.NativeSamples.Negative037
import P196.FoldedDFAMonitor.NativeSamples.Negative040
import P196.FoldedDFAMonitor.NativeSamples.Negative045
import P196.FoldedDFAMonitor.NativeSamples.Negative063
import P196.FoldedDFAMonitor.NativeSamples.Negative066
import P196.FoldedDFAMonitor.TwentyOneStateLowerBound.NegativeParts.Part02

namespace Agent104.DFASafety.Native22CoreFacts.Base.Part05
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def words : List Word := [
  ⟨[15], some 12⟩,
  ⟨[15], some 14⟩,
  ⟨[15], none⟩,
  ⟨[16, 7], some 0⟩,
  ⟨[16], some 0⟩,
  ⟨[16], some 10⟩,
  ⟨[16], some 14⟩,
  ⟨[16], some 16⟩,
  ⟨[16], some 18⟩,
  ⟨[16], none⟩,
  ⟨[17, 2], some 14⟩,
  ⟨[17, 2], some 18⟩,
  ⟨[18, 1], some 16⟩,
  ⟨[18, 2], none⟩,
  ⟨[18, 7], some 8⟩,
  ⟨[18, 7], some 14⟩,
  ⟨[18, 7], some 16⟩,
  ⟨[18, 7], none⟩,
  ⟨[18, 9], some 0⟩,
  ⟨[18, 9], some 16⟩,
  ⟨[18], some 0⟩,
  ⟨[18], some 2⟩,
  ⟨[18], some 4⟩,
  ⟨[18], some 6⟩,
  ⟨[18], some 8⟩,
  ⟨[18], some 10⟩,
  ⟨[18], some 12⟩,
  ⟨[18], some 14⟩,
  ⟨[18], some 16⟩,
  ⟨[18], some 18⟩,
  ⟨[18], none⟩,
  ⟨[1], some 0⟩,
  ⟨[1], some 2⟩,
  ⟨[1], some 4⟩,
  ⟨[1], some 6⟩,
  ⟨[1], some 8⟩,
  ⟨[1], some 10⟩,
  ⟨[1], some 12⟩,
  ⟨[1], some 14⟩,
  ⟨[1], some 16⟩,
  ⟨[1], some 18⟩,
  ⟨[1], none⟩,
  ⟨[2, 0], some 10⟩,
  ⟨[2, 0], none⟩,
  ⟨[2, 1, 15], some 10⟩,
  ⟨[2, 1, 17], some 14⟩,
  ⟨[2, 1, 7], none⟩,
  ⟨[2, 10, 10], none⟩,
  ⟨[2, 10, 13], none⟩,
  ⟨[2, 10, 14], none⟩,
  ⟨[2, 10, 9], none⟩,
  ⟨[2, 10], some 4⟩,
  ⟨[2, 10], some 10⟩,
  ⟨[2, 10], some 14⟩,
  ⟨[2, 10], none⟩,
  ⟨[2, 11], some 14⟩,
  ⟨[2, 13, 7], none⟩,
  ⟨[2, 13], some 0⟩,
  ⟨[2, 13], some 16⟩,
  ⟨[2, 13], none⟩,
  ⟨[2, 14], some 4⟩,
  ⟨[2, 14], some 14⟩,
  ⟨[2, 14], none⟩,
  ⟨[2, 15, 1], none⟩
]

theorem words_rejected {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) :
    ∀ w ∈ words, ¬ M.accepts w := by
  intro w hw
  change w ∈ [⟨[15], some 12⟩, ⟨[15], some 14⟩, ⟨[15], none⟩, ⟨[16, 7], some 0⟩, ⟨[16], some 0⟩, ⟨[16], some 10⟩, ⟨[16], some 14⟩, ⟨[16], some 16⟩, ⟨[16], some 18⟩, ⟨[16], none⟩, ⟨[17, 2], some 14⟩, ⟨[17, 2], some 18⟩, ⟨[18, 1], some 16⟩, ⟨[18, 2], none⟩, ⟨[18, 7], some 8⟩, ⟨[18, 7], some 14⟩, ⟨[18, 7], some 16⟩, ⟨[18, 7], none⟩, ⟨[18, 9], some 0⟩, ⟨[18, 9], some 16⟩, ⟨[18], some 0⟩, ⟨[18], some 2⟩, ⟨[18], some 4⟩, ⟨[18], some 6⟩, ⟨[18], some 8⟩, ⟨[18], some 10⟩, ⟨[18], some 12⟩, ⟨[18], some 14⟩, ⟨[18], some 16⟩, ⟨[18], some 18⟩, ⟨[18], none⟩, ⟨[1], some 0⟩, ⟨[1], some 2⟩, ⟨[1], some 4⟩, ⟨[1], some 6⟩, ⟨[1], some 8⟩, ⟨[1], some 10⟩, ⟨[1], some 12⟩, ⟨[1], some 14⟩, ⟨[1], some 16⟩, ⟨[1], some 18⟩, ⟨[1], none⟩, ⟨[2, 0], some 10⟩, ⟨[2, 0], none⟩, ⟨[2, 1, 15], some 10⟩, ⟨[2, 1, 17], some 14⟩, ⟨[2, 1, 7], none⟩, ⟨[2, 10, 10], none⟩, ⟨[2, 10, 13], none⟩, ⟨[2, 10, 14], none⟩, ⟨[2, 10, 9], none⟩, ⟨[2, 10], some 4⟩, ⟨[2, 10], some 10⟩, ⟨[2, 10], some 14⟩, ⟨[2, 10], none⟩, ⟨[2, 11], some 14⟩, ⟨[2, 13, 7], none⟩, ⟨[2, 13], some 0⟩, ⟨[2, 13], some 16⟩, ⟨[2, 13], none⟩, ⟨[2, 14], some 4⟩, ⟨[2, 14], some 14⟩, ⟨[2, 14], none⟩, ⟨[2, 15, 1], none⟩] at hw
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative017.row12.initial Agent104.DFASafety.NativeSamples.Negative017.row12.tail Agent104.DFASafety.NativeSamples.Negative017.row12_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative017.row13.initial Agent104.DFASafety.NativeSamples.Negative017.row13.tail Agent104.DFASafety.NativeSamples.Negative017.row13_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative017.row15.initial Agent104.DFASafety.NativeSamples.Negative017.row15.tail Agent104.DFASafety.NativeSamples.Negative017.row15_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative063.row03.initial Agent104.DFASafety.NativeSamples.Negative063.row03.tail Agent104.DFASafety.NativeSamples.Negative063.row03_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative017.row16.initial Agent104.DFASafety.NativeSamples.Negative017.row16.tail Agent104.DFASafety.NativeSamples.Negative017.row16_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative017.row21.initial Agent104.DFASafety.NativeSamples.Negative017.row21.tail Agent104.DFASafety.NativeSamples.Negative017.row21_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative017.row23.initial Agent104.DFASafety.NativeSamples.Negative017.row23.tail Agent104.DFASafety.NativeSamples.Negative017.row23_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative018.row00.initial Agent104.DFASafety.NativeSamples.Negative018.row00.tail Agent104.DFASafety.NativeSamples.Negative018.row00_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative018.row01.initial Agent104.DFASafety.NativeSamples.Negative018.row01.tail Agent104.DFASafety.NativeSamples.Negative018.row01_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative018.row02.initial Agent104.DFASafety.NativeSamples.Negative018.row02.tail Agent104.DFASafety.NativeSamples.Negative018.row02_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative019.row00.initial Agent104.DFASafety.NativeSamples.Negative019.row00.tail Agent104.DFASafety.NativeSamples.Negative019.row00_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative040.row21.initial Agent104.DFASafety.NativeSamples.Negative040.row21.tail Agent104.DFASafety.NativeSamples.Negative040.row21_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative035.row17.initial Agent104.DFASafety.NativeSamples.Negative035.row17.tail Agent104.DFASafety.NativeSamples.Negative035.row17_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative019.row02.initial Agent104.DFASafety.NativeSamples.Negative019.row02.tail Agent104.DFASafety.NativeSamples.Negative019.row02_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative036.row04.initial Agent104.DFASafety.NativeSamples.Negative036.row04.tail Agent104.DFASafety.NativeSamples.Negative036.row04_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative019.row03.initial Agent104.DFASafety.NativeSamples.Negative019.row03.tail Agent104.DFASafety.NativeSamples.Negative019.row03_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative036.row05.initial Agent104.DFASafety.NativeSamples.Negative036.row05.tail Agent104.DFASafety.NativeSamples.Negative036.row05_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative019.row04.initial Agent104.DFASafety.NativeSamples.Negative019.row04.tail Agent104.DFASafety.NativeSamples.Negative019.row04_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative066.row23.initial Agent104.DFASafety.NativeSamples.Negative066.row23.tail Agent104.DFASafety.NativeSamples.Negative066.row23_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative036.row10.initial Agent104.DFASafety.NativeSamples.Negative036.row10.tail Agent104.DFASafety.NativeSamples.Negative036.row10_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative019.row07.initial Agent104.DFASafety.NativeSamples.Negative019.row07.tail Agent104.DFASafety.NativeSamples.Negative019.row07_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative019.row08.initial Agent104.DFASafety.NativeSamples.Negative019.row08.tail Agent104.DFASafety.NativeSamples.Negative019.row08_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative019.row09.initial Agent104.DFASafety.NativeSamples.Negative019.row09.tail Agent104.DFASafety.NativeSamples.Negative019.row09_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative019.row10.initial Agent104.DFASafety.NativeSamples.Negative019.row10.tail Agent104.DFASafety.NativeSamples.Negative019.row10_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative019.row11.initial Agent104.DFASafety.NativeSamples.Negative019.row11.tail Agent104.DFASafety.NativeSamples.Negative019.row11_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative019.row12.initial Agent104.DFASafety.NativeSamples.Negative019.row12.tail Agent104.DFASafety.NativeSamples.Negative019.row12_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative019.row13.initial Agent104.DFASafety.NativeSamples.Negative019.row13.tail Agent104.DFASafety.NativeSamples.Negative019.row13_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative019.row14.initial Agent104.DFASafety.NativeSamples.Negative019.row14.tail Agent104.DFASafety.NativeSamples.Negative019.row14_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative019.row15.initial Agent104.DFASafety.NativeSamples.Negative019.row15.tail Agent104.DFASafety.NativeSamples.Negative019.row15_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative019.row16.initial Agent104.DFASafety.NativeSamples.Negative019.row16.tail Agent104.DFASafety.NativeSamples.Negative019.row16_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative020.row00.initial Agent104.DFASafety.NativeSamples.Negative020.row00.tail Agent104.DFASafety.NativeSamples.Negative020.row00_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative012.row20.initial Agent104.DFASafety.NativeSamples.Negative012.row20.tail Agent104.DFASafety.NativeSamples.Negative012.row20_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative012.row21.initial Agent104.DFASafety.NativeSamples.Negative012.row21.tail Agent104.DFASafety.NativeSamples.Negative012.row21_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative012.row22.initial Agent104.DFASafety.NativeSamples.Negative012.row22.tail Agent104.DFASafety.NativeSamples.Negative012.row22_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative012.row23.initial Agent104.DFASafety.NativeSamples.Negative012.row23.tail Agent104.DFASafety.NativeSamples.Negative012.row23_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative013.row00.initial Agent104.DFASafety.NativeSamples.Negative013.row00.tail Agent104.DFASafety.NativeSamples.Negative013.row00_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative013.row01.initial Agent104.DFASafety.NativeSamples.Negative013.row01.tail Agent104.DFASafety.NativeSamples.Negative013.row01_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative013.row02.initial Agent104.DFASafety.NativeSamples.Negative013.row02.tail Agent104.DFASafety.NativeSamples.Negative013.row02_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative013.row03.initial Agent104.DFASafety.NativeSamples.Negative013.row03.tail Agent104.DFASafety.NativeSamples.Negative013.row03_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative013.row04.initial Agent104.DFASafety.NativeSamples.Negative013.row04.tail Agent104.DFASafety.NativeSamples.Negative013.row04_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative013.row05.initial Agent104.DFASafety.NativeSamples.Negative013.row05.tail Agent104.DFASafety.NativeSamples.Negative013.row05_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative013.row06.initial Agent104.DFASafety.NativeSamples.Negative013.row06.tail Agent104.DFASafety.NativeSamples.Negative013.row06_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative020.row06.initial Agent104.DFASafety.NativeSamples.Negative020.row06.tail Agent104.DFASafety.NativeSamples.Negative020.row06_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative020.row10.initial Agent104.DFASafety.NativeSamples.Negative020.row10.tail Agent104.DFASafety.NativeSamples.Negative020.row10_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative005.row05.initial Agent104.DFASafety.NativeSamples.Negative005.row05.tail Agent104.DFASafety.NativeSamples.Negative005.row05_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative037.row05.initial Agent104.DFASafety.NativeSamples.Negative037.row05.tail Agent104.DFASafety.NativeSamples.Negative037.row05_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative021.row03.initial Agent104.DFASafety.NativeSamples.Negative021.row03.tail Agent104.DFASafety.NativeSamples.Negative021.row03_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative045.row16.initial Agent104.DFASafety.NativeSamples.Negative045.row16.tail Agent104.DFASafety.NativeSamples.Negative045.row16_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative023.row13.initial Agent104.DFASafety.NativeSamples.Negative023.row13.tail Agent104.DFASafety.NativeSamples.Negative023.row13_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative011.row21.initial Agent104.DFASafety.NativeSamples.Negative011.row21.tail Agent104.DFASafety.NativeSamples.Negative011.row21_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative045.row17.initial Agent104.DFASafety.NativeSamples.Negative045.row17.tail Agent104.DFASafety.NativeSamples.Negative045.row17_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative021.row05.initial Agent104.DFASafety.NativeSamples.Negative021.row05.tail Agent104.DFASafety.NativeSamples.Negative021.row05_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative021.row08.initial Agent104.DFASafety.NativeSamples.Negative021.row08.tail Agent104.DFASafety.NativeSamples.Negative021.row08_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative021.row09.initial Agent104.DFASafety.NativeSamples.Negative021.row09.tail Agent104.DFASafety.NativeSamples.Negative021.row09_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative021.row12.initial Agent104.DFASafety.NativeSamples.Negative021.row12.tail Agent104.DFASafety.NativeSamples.Negative021.row12_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative021.row18.initial Agent104.DFASafety.NativeSamples.Negative021.row18.tail Agent104.DFASafety.NativeSamples.Negative021.row18_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative021.row15.initial Agent104.DFASafety.NativeSamples.Negative021.row15.tail Agent104.DFASafety.NativeSamples.Negative021.row15_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative022.row02.initial Agent104.DFASafety.NativeSamples.Negative022.row02.tail Agent104.DFASafety.NativeSamples.Negative022.row02_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative010.row11.initial Agent104.DFASafety.NativeSamples.Negative010.row11.tail Agent104.DFASafety.NativeSamples.Negative010.row11_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative022.row04.initial Agent104.DFASafety.NativeSamples.Negative022.row04.tail Agent104.DFASafety.NativeSamples.Negative022.row04_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative022.row06.initial Agent104.DFASafety.NativeSamples.Negative022.row06.tail Agent104.DFASafety.NativeSamples.Negative022.row06_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative022.row10.initial Agent104.DFASafety.NativeSamples.Negative022.row10.tail Agent104.DFASafety.NativeSamples.Negative022.row10_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative022.row12.initial Agent104.DFASafety.NativeSamples.Negative022.row12.tail Agent104.DFASafety.NativeSamples.Negative022.row12_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part02.row58.initial Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part02.row58.tail Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part02.row58_checked _ (by decide +kernel)
  cases hw

theorem word_index_mem : ∀ j : Fin 64, wordAt (320 + j.val) ∈ words := by
  decide +kernel

#print axioms words_rejected
#print axioms word_index_mem
end Agent104.DFASafety.Native22CoreFacts.Base.Part05
