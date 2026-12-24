import P196.FoldedDFAMonitor.Native22CoreFacts.Data
import P196.FoldedDFAMonitor.NativeContinuation.Core
import P196.FoldedDFAMonitor.NativeSamples.Negative000
import P196.FoldedDFAMonitor.NativeSamples.Negative001
import P196.FoldedDFAMonitor.NativeSamples.Negative002
import P196.FoldedDFAMonitor.NativeSamples.Negative003
import P196.FoldedDFAMonitor.NativeSamples.Negative004
import P196.FoldedDFAMonitor.NativeSamples.Negative005
import P196.FoldedDFAMonitor.NativeSamples.Negative006
import P196.FoldedDFAMonitor.NativeSamples.Negative037
import P196.FoldedDFAMonitor.NativeSamples.Negative045
import P196.FoldedDFAMonitor.NativeSamples.Negative046
import P196.FoldedDFAMonitor.NativeSamples.Negative064

namespace Agent104.DFASafety.Native22CoreFacts.Base.Part00
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def words : List Word := [
  ⟨[1, 0, 10], some 0⟩,
  ⟨[1, 0, 10], none⟩,
  ⟨[1, 0, 7], some 0⟩,
  ⟨[1, 0], some 0⟩,
  ⟨[1, 0], some 4⟩,
  ⟨[1, 0], some 10⟩,
  ⟨[1, 0], some 14⟩,
  ⟨[1, 0], some 16⟩,
  ⟨[1, 0], some 18⟩,
  ⟨[1, 0], none⟩,
  ⟨[1, 1, 1], some 2⟩,
  ⟨[1, 1, 1], none⟩,
  ⟨[1, 1, 4, 10], none⟩,
  ⟨[1, 1, 7], none⟩,
  ⟨[1, 1, 9], none⟩,
  ⟨[1, 10, 6, 14], some 14⟩,
  ⟨[1, 10], some 0⟩,
  ⟨[1, 10], some 4⟩,
  ⟨[1, 10], some 8⟩,
  ⟨[1, 10], some 10⟩,
  ⟨[1, 10], some 12⟩,
  ⟨[1, 10], some 14⟩,
  ⟨[1, 10], some 16⟩,
  ⟨[1, 10], some 18⟩,
  ⟨[1, 10], none⟩,
  ⟨[1, 11, 10], none⟩,
  ⟨[1, 11], some 0⟩,
  ⟨[1, 11], some 10⟩,
  ⟨[1, 11], some 12⟩,
  ⟨[1, 11], some 14⟩,
  ⟨[1, 11], some 16⟩,
  ⟨[1, 11], some 18⟩,
  ⟨[1, 11], none⟩,
  ⟨[1, 13], some 4⟩,
  ⟨[1, 13], some 10⟩,
  ⟨[1, 13], some 14⟩,
  ⟨[1, 13], some 16⟩,
  ⟨[1, 13], some 18⟩,
  ⟨[1, 13], none⟩,
  ⟨[1, 14], some 0⟩,
  ⟨[1, 14], some 8⟩,
  ⟨[1, 14], some 10⟩,
  ⟨[1, 14], some 14⟩,
  ⟨[1, 14], some 16⟩,
  ⟨[1, 14], some 18⟩,
  ⟨[1, 14], none⟩,
  ⟨[1, 15], some 10⟩,
  ⟨[1, 15], some 14⟩,
  ⟨[1, 15], some 16⟩,
  ⟨[1, 15], some 18⟩,
  ⟨[1, 15], none⟩,
  ⟨[1, 16], some 0⟩,
  ⟨[1, 16], some 10⟩,
  ⟨[1, 16], some 14⟩,
  ⟨[1, 16], some 16⟩,
  ⟨[1, 16], some 18⟩,
  ⟨[1, 16], none⟩,
  ⟨[1, 17], some 10⟩,
  ⟨[1, 17], some 14⟩,
  ⟨[1, 17], some 16⟩,
  ⟨[1, 17], some 18⟩,
  ⟨[1, 17], none⟩,
  ⟨[1, 1], some 0⟩,
  ⟨[1, 1], some 10⟩
]

theorem words_rejected {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) :
    ∀ w ∈ words, ¬ M.accepts w := by
  intro w hw
  change w ∈ [⟨[1, 0, 10], some 0⟩, ⟨[1, 0, 10], none⟩, ⟨[1, 0, 7], some 0⟩, ⟨[1, 0], some 0⟩, ⟨[1, 0], some 4⟩, ⟨[1, 0], some 10⟩, ⟨[1, 0], some 14⟩, ⟨[1, 0], some 16⟩, ⟨[1, 0], some 18⟩, ⟨[1, 0], none⟩, ⟨[1, 1, 1], some 2⟩, ⟨[1, 1, 1], none⟩, ⟨[1, 1, 4, 10], none⟩, ⟨[1, 1, 7], none⟩, ⟨[1, 1, 9], none⟩, ⟨[1, 10, 6, 14], some 14⟩, ⟨[1, 10], some 0⟩, ⟨[1, 10], some 4⟩, ⟨[1, 10], some 8⟩, ⟨[1, 10], some 10⟩, ⟨[1, 10], some 12⟩, ⟨[1, 10], some 14⟩, ⟨[1, 10], some 16⟩, ⟨[1, 10], some 18⟩, ⟨[1, 10], none⟩, ⟨[1, 11, 10], none⟩, ⟨[1, 11], some 0⟩, ⟨[1, 11], some 10⟩, ⟨[1, 11], some 12⟩, ⟨[1, 11], some 14⟩, ⟨[1, 11], some 16⟩, ⟨[1, 11], some 18⟩, ⟨[1, 11], none⟩, ⟨[1, 13], some 4⟩, ⟨[1, 13], some 10⟩, ⟨[1, 13], some 14⟩, ⟨[1, 13], some 16⟩, ⟨[1, 13], some 18⟩, ⟨[1, 13], none⟩, ⟨[1, 14], some 0⟩, ⟨[1, 14], some 8⟩, ⟨[1, 14], some 10⟩, ⟨[1, 14], some 14⟩, ⟨[1, 14], some 16⟩, ⟨[1, 14], some 18⟩, ⟨[1, 14], none⟩, ⟨[1, 15], some 10⟩, ⟨[1, 15], some 14⟩, ⟨[1, 15], some 16⟩, ⟨[1, 15], some 18⟩, ⟨[1, 15], none⟩, ⟨[1, 16], some 0⟩, ⟨[1, 16], some 10⟩, ⟨[1, 16], some 14⟩, ⟨[1, 16], some 16⟩, ⟨[1, 16], some 18⟩, ⟨[1, 16], none⟩, ⟨[1, 17], some 10⟩, ⟨[1, 17], some 14⟩, ⟨[1, 17], some 16⟩, ⟨[1, 17], some 18⟩, ⟨[1, 17], none⟩, ⟨[1, 1], some 0⟩, ⟨[1, 1], some 10⟩] at hw
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative037.row03.initial Agent104.DFASafety.NativeSamples.Negative037.row03.tail Agent104.DFASafety.NativeSamples.Negative037.row03_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative046.row12.initial Agent104.DFASafety.NativeSamples.Negative046.row12.tail Agent104.DFASafety.NativeSamples.Negative046.row12_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative001.row10.initial Agent104.DFASafety.NativeSamples.Negative001.row10.tail Agent104.DFASafety.NativeSamples.Negative001.row10_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative000.row09.initial Agent104.DFASafety.NativeSamples.Negative000.row09.tail Agent104.DFASafety.NativeSamples.Negative000.row09_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative000.row11.initial Agent104.DFASafety.NativeSamples.Negative000.row11.tail Agent104.DFASafety.NativeSamples.Negative000.row11_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative000.row14.initial Agent104.DFASafety.NativeSamples.Negative000.row14.tail Agent104.DFASafety.NativeSamples.Negative000.row14_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative000.row16.initial Agent104.DFASafety.NativeSamples.Negative000.row16.tail Agent104.DFASafety.NativeSamples.Negative000.row16_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative000.row17.initial Agent104.DFASafety.NativeSamples.Negative000.row17.tail Agent104.DFASafety.NativeSamples.Negative000.row17_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative000.row18.initial Agent104.DFASafety.NativeSamples.Negative000.row18.tail Agent104.DFASafety.NativeSamples.Negative000.row18_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative000.row19.initial Agent104.DFASafety.NativeSamples.Negative000.row19.tail Agent104.DFASafety.NativeSamples.Negative000.row19_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative064.row19.initial Agent104.DFASafety.NativeSamples.Negative064.row19.tail Agent104.DFASafety.NativeSamples.Negative064.row19_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative001.row23.initial Agent104.DFASafety.NativeSamples.Negative001.row23.tail Agent104.DFASafety.NativeSamples.Negative001.row23_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative045.row14.initial Agent104.DFASafety.NativeSamples.Negative045.row14.tail Agent104.DFASafety.NativeSamples.Negative045.row14_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative002.row05.initial Agent104.DFASafety.NativeSamples.Negative002.row05.tail Agent104.DFASafety.NativeSamples.Negative002.row05_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative002.row06.initial Agent104.DFASafety.NativeSamples.Negative002.row06.tail Agent104.DFASafety.NativeSamples.Negative002.row06_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative002.row17.initial Agent104.DFASafety.NativeSamples.Negative002.row17.tail Agent104.DFASafety.NativeSamples.Negative002.row17_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative002.row07.initial Agent104.DFASafety.NativeSamples.Negative002.row07.tail Agent104.DFASafety.NativeSamples.Negative002.row07_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative002.row09.initial Agent104.DFASafety.NativeSamples.Negative002.row09.tail Agent104.DFASafety.NativeSamples.Negative002.row09_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative002.row10.initial Agent104.DFASafety.NativeSamples.Negative002.row10.tail Agent104.DFASafety.NativeSamples.Negative002.row10_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative002.row11.initial Agent104.DFASafety.NativeSamples.Negative002.row11.tail Agent104.DFASafety.NativeSamples.Negative002.row11_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative002.row12.initial Agent104.DFASafety.NativeSamples.Negative002.row12.tail Agent104.DFASafety.NativeSamples.Negative002.row12_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative002.row13.initial Agent104.DFASafety.NativeSamples.Negative002.row13.tail Agent104.DFASafety.NativeSamples.Negative002.row13_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative002.row14.initial Agent104.DFASafety.NativeSamples.Negative002.row14.tail Agent104.DFASafety.NativeSamples.Negative002.row14_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative002.row15.initial Agent104.DFASafety.NativeSamples.Negative002.row15.tail Agent104.DFASafety.NativeSamples.Negative002.row15_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative002.row16.initial Agent104.DFASafety.NativeSamples.Negative002.row16.tail Agent104.DFASafety.NativeSamples.Negative002.row16_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative003.row05.initial Agent104.DFASafety.NativeSamples.Negative003.row05.tail Agent104.DFASafety.NativeSamples.Negative003.row05_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative002.row18.initial Agent104.DFASafety.NativeSamples.Negative002.row18.tail Agent104.DFASafety.NativeSamples.Negative002.row18_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative002.row23.initial Agent104.DFASafety.NativeSamples.Negative002.row23.tail Agent104.DFASafety.NativeSamples.Negative002.row23_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative003.row00.initial Agent104.DFASafety.NativeSamples.Negative003.row00.tail Agent104.DFASafety.NativeSamples.Negative003.row00_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative003.row01.initial Agent104.DFASafety.NativeSamples.Negative003.row01.tail Agent104.DFASafety.NativeSamples.Negative003.row01_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative003.row02.initial Agent104.DFASafety.NativeSamples.Negative003.row02.tail Agent104.DFASafety.NativeSamples.Negative003.row02_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative003.row03.initial Agent104.DFASafety.NativeSamples.Negative003.row03.tail Agent104.DFASafety.NativeSamples.Negative003.row03_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative003.row04.initial Agent104.DFASafety.NativeSamples.Negative003.row04.tail Agent104.DFASafety.NativeSamples.Negative003.row04_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative003.row16.initial Agent104.DFASafety.NativeSamples.Negative003.row16.tail Agent104.DFASafety.NativeSamples.Negative003.row16_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative003.row19.initial Agent104.DFASafety.NativeSamples.Negative003.row19.tail Agent104.DFASafety.NativeSamples.Negative003.row19_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative004.row00.initial Agent104.DFASafety.NativeSamples.Negative004.row00.tail Agent104.DFASafety.NativeSamples.Negative004.row00_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative004.row01.initial Agent104.DFASafety.NativeSamples.Negative004.row01.tail Agent104.DFASafety.NativeSamples.Negative004.row01_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative004.row02.initial Agent104.DFASafety.NativeSamples.Negative004.row02.tail Agent104.DFASafety.NativeSamples.Negative004.row02_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative004.row03.initial Agent104.DFASafety.NativeSamples.Negative004.row03.tail Agent104.DFASafety.NativeSamples.Negative004.row03_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative004.row04.initial Agent104.DFASafety.NativeSamples.Negative004.row04.tail Agent104.DFASafety.NativeSamples.Negative004.row04_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative004.row06.initial Agent104.DFASafety.NativeSamples.Negative004.row06.tail Agent104.DFASafety.NativeSamples.Negative004.row06_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative004.row07.initial Agent104.DFASafety.NativeSamples.Negative004.row07.tail Agent104.DFASafety.NativeSamples.Negative004.row07_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative004.row09.initial Agent104.DFASafety.NativeSamples.Negative004.row09.tail Agent104.DFASafety.NativeSamples.Negative004.row09_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative004.row10.initial Agent104.DFASafety.NativeSamples.Negative004.row10.tail Agent104.DFASafety.NativeSamples.Negative004.row10_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative004.row11.initial Agent104.DFASafety.NativeSamples.Negative004.row11.tail Agent104.DFASafety.NativeSamples.Negative004.row11_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative004.row12.initial Agent104.DFASafety.NativeSamples.Negative004.row12.tail Agent104.DFASafety.NativeSamples.Negative004.row12_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative004.row17.initial Agent104.DFASafety.NativeSamples.Negative004.row17.tail Agent104.DFASafety.NativeSamples.Negative004.row17_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative004.row18.initial Agent104.DFASafety.NativeSamples.Negative004.row18.tail Agent104.DFASafety.NativeSamples.Negative004.row18_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative004.row19.initial Agent104.DFASafety.NativeSamples.Negative004.row19.tail Agent104.DFASafety.NativeSamples.Negative004.row19_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative004.row20.initial Agent104.DFASafety.NativeSamples.Negative004.row20.tail Agent104.DFASafety.NativeSamples.Negative004.row20_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative004.row21.initial Agent104.DFASafety.NativeSamples.Negative004.row21.tail Agent104.DFASafety.NativeSamples.Negative004.row21_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative005.row00.initial Agent104.DFASafety.NativeSamples.Negative005.row00.tail Agent104.DFASafety.NativeSamples.Negative005.row00_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative005.row04.initial Agent104.DFASafety.NativeSamples.Negative005.row04.tail Agent104.DFASafety.NativeSamples.Negative005.row04_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative005.row06.initial Agent104.DFASafety.NativeSamples.Negative005.row06.tail Agent104.DFASafety.NativeSamples.Negative005.row06_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative005.row07.initial Agent104.DFASafety.NativeSamples.Negative005.row07.tail Agent104.DFASafety.NativeSamples.Negative005.row07_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative005.row08.initial Agent104.DFASafety.NativeSamples.Negative005.row08.tail Agent104.DFASafety.NativeSamples.Negative005.row08_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative005.row09.initial Agent104.DFASafety.NativeSamples.Negative005.row09.tail Agent104.DFASafety.NativeSamples.Negative005.row09_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative005.row12.initial Agent104.DFASafety.NativeSamples.Negative005.row12.tail Agent104.DFASafety.NativeSamples.Negative005.row12_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative005.row14.initial Agent104.DFASafety.NativeSamples.Negative005.row14.tail Agent104.DFASafety.NativeSamples.Negative005.row14_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative005.row15.initial Agent104.DFASafety.NativeSamples.Negative005.row15.tail Agent104.DFASafety.NativeSamples.Negative005.row15_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative006.row00.initial Agent104.DFASafety.NativeSamples.Negative006.row00.tail Agent104.DFASafety.NativeSamples.Negative006.row00_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative006.row01.initial Agent104.DFASafety.NativeSamples.Negative006.row01.tail Agent104.DFASafety.NativeSamples.Negative006.row01_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative001.row14.initial Agent104.DFASafety.NativeSamples.Negative001.row14.tail Agent104.DFASafety.NativeSamples.Negative001.row14_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative001.row17.initial Agent104.DFASafety.NativeSamples.Negative001.row17.tail Agent104.DFASafety.NativeSamples.Negative001.row17_checked
  cases hw

theorem word_index_mem : ∀ j : Fin 64, wordAt (0 + j.val) ∈ words := by
  decide +kernel

#print axioms words_rejected
#print axioms word_index_mem
end Agent104.DFASafety.Native22CoreFacts.Base.Part00
