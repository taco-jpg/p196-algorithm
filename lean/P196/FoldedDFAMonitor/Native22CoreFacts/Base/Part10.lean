import P196.FoldedDFAMonitor.Native22CoreFacts.Data
import P196.FoldedDFAMonitor.NativeContinuation.Core
import P196.FoldedDFAMonitor.NativeSamples.Negative005
import P196.FoldedDFAMonitor.NativeSamples.Negative010
import P196.FoldedDFAMonitor.NativeSamples.Negative021
import P196.FoldedDFAMonitor.NativeSamples.Negative022
import P196.FoldedDFAMonitor.NativeSamples.Negative026
import P196.FoldedDFAMonitor.NativeSamples.Negative038
import P196.FoldedDFAMonitor.NativeSamples.Negative044
import P196.FoldedDFAMonitor.NativeSamples.Negative045
import P196.FoldedDFAMonitor.NativeSamples.Negative046
import P196.FoldedDFAMonitor.NativeSamples.Negative047
import P196.FoldedDFAMonitor.NativeSamples.Negative048

namespace Agent104.DFASafety.Native22CoreFacts.Base.Part10
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def words : List Word := [
  ⟨[5, 1], some 10⟩,
  ⟨[5, 1], some 14⟩,
  ⟨[5, 1], some 16⟩,
  ⟨[5, 1], some 18⟩,
  ⟨[5, 1], none⟩,
  ⟨[5, 2], some 10⟩,
  ⟨[5, 2], some 14⟩,
  ⟨[5, 2], some 16⟩,
  ⟨[5, 2], some 18⟩,
  ⟨[5, 2], none⟩,
  ⟨[5, 3, 2], none⟩,
  ⟨[5, 3, 8], none⟩,
  ⟨[5, 3], some 10⟩,
  ⟨[5, 3], some 14⟩,
  ⟨[5, 3], some 18⟩,
  ⟨[5, 3], none⟩,
  ⟨[5, 4], some 0⟩,
  ⟨[5, 4], some 10⟩,
  ⟨[5, 4], some 14⟩,
  ⟨[5, 4], none⟩,
  ⟨[5, 5], some 0⟩,
  ⟨[5, 5], some 10⟩,
  ⟨[5, 5], some 16⟩,
  ⟨[5, 5], some 18⟩,
  ⟨[5, 5], none⟩,
  ⟨[5, 6, 14], some 14⟩,
  ⟨[5, 6, 7], some 12⟩,
  ⟨[5, 6], some 10⟩,
  ⟨[5, 6], some 14⟩,
  ⟨[5, 6], some 16⟩,
  ⟨[5, 6], some 18⟩,
  ⟨[5, 6], none⟩,
  ⟨[5, 7, 0], none⟩,
  ⟨[5, 7, 11, 10], none⟩,
  ⟨[5, 7, 2], none⟩,
  ⟨[5, 7], some 0⟩,
  ⟨[5, 7], some 2⟩,
  ⟨[5, 7], some 4⟩,
  ⟨[5, 7], some 10⟩,
  ⟨[5, 7], some 14⟩,
  ⟨[5, 7], none⟩,
  ⟨[5, 8, 4], none⟩,
  ⟨[5, 8], some 0⟩,
  ⟨[5, 8], some 10⟩,
  ⟨[5, 8], some 14⟩,
  ⟨[5, 8], none⟩,
  ⟨[5, 9, 3], none⟩,
  ⟨[5, 9, 4], some 6⟩,
  ⟨[5, 9], some 0⟩,
  ⟨[5, 9], some 4⟩,
  ⟨[5, 9], some 8⟩,
  ⟨[5, 9], some 10⟩,
  ⟨[5, 9], some 16⟩,
  ⟨[5, 9], some 18⟩,
  ⟨[5, 9], none⟩,
  ⟨[5], some 0⟩,
  ⟨[5], some 2⟩,
  ⟨[5], some 4⟩,
  ⟨[5], some 6⟩,
  ⟨[5], some 8⟩,
  ⟨[5], some 10⟩,
  ⟨[5], some 12⟩,
  ⟨[5], some 14⟩,
  ⟨[5], some 16⟩
]

theorem words_rejected {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) :
    ∀ w ∈ words, ¬ M.accepts w := by
  intro w hw
  change w ∈ [⟨[5, 1], some 10⟩, ⟨[5, 1], some 14⟩, ⟨[5, 1], some 16⟩, ⟨[5, 1], some 18⟩, ⟨[5, 1], none⟩, ⟨[5, 2], some 10⟩, ⟨[5, 2], some 14⟩, ⟨[5, 2], some 16⟩, ⟨[5, 2], some 18⟩, ⟨[5, 2], none⟩, ⟨[5, 3, 2], none⟩, ⟨[5, 3, 8], none⟩, ⟨[5, 3], some 10⟩, ⟨[5, 3], some 14⟩, ⟨[5, 3], some 18⟩, ⟨[5, 3], none⟩, ⟨[5, 4], some 0⟩, ⟨[5, 4], some 10⟩, ⟨[5, 4], some 14⟩, ⟨[5, 4], none⟩, ⟨[5, 5], some 0⟩, ⟨[5, 5], some 10⟩, ⟨[5, 5], some 16⟩, ⟨[5, 5], some 18⟩, ⟨[5, 5], none⟩, ⟨[5, 6, 14], some 14⟩, ⟨[5, 6, 7], some 12⟩, ⟨[5, 6], some 10⟩, ⟨[5, 6], some 14⟩, ⟨[5, 6], some 16⟩, ⟨[5, 6], some 18⟩, ⟨[5, 6], none⟩, ⟨[5, 7, 0], none⟩, ⟨[5, 7, 11, 10], none⟩, ⟨[5, 7, 2], none⟩, ⟨[5, 7], some 0⟩, ⟨[5, 7], some 2⟩, ⟨[5, 7], some 4⟩, ⟨[5, 7], some 10⟩, ⟨[5, 7], some 14⟩, ⟨[5, 7], none⟩, ⟨[5, 8, 4], none⟩, ⟨[5, 8], some 0⟩, ⟨[5, 8], some 10⟩, ⟨[5, 8], some 14⟩, ⟨[5, 8], none⟩, ⟨[5, 9, 3], none⟩, ⟨[5, 9, 4], some 6⟩, ⟨[5, 9], some 0⟩, ⟨[5, 9], some 4⟩, ⟨[5, 9], some 8⟩, ⟨[5, 9], some 10⟩, ⟨[5, 9], some 16⟩, ⟨[5, 9], some 18⟩, ⟨[5, 9], none⟩, ⟨[5], some 0⟩, ⟨[5], some 2⟩, ⟨[5], some 4⟩, ⟨[5], some 6⟩, ⟨[5], some 8⟩, ⟨[5], some 10⟩, ⟨[5], some 12⟩, ⟨[5], some 14⟩, ⟨[5], some 16⟩] at hw
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative044.row04.initial Agent104.DFASafety.NativeSamples.Negative044.row04.tail Agent104.DFASafety.NativeSamples.Negative044.row04_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative044.row05.initial Agent104.DFASafety.NativeSamples.Negative044.row05.tail Agent104.DFASafety.NativeSamples.Negative044.row05_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative044.row06.initial Agent104.DFASafety.NativeSamples.Negative044.row06.tail Agent104.DFASafety.NativeSamples.Negative044.row06_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative044.row07.initial Agent104.DFASafety.NativeSamples.Negative044.row07.tail Agent104.DFASafety.NativeSamples.Negative044.row07_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative044.row08.initial Agent104.DFASafety.NativeSamples.Negative044.row08.tail Agent104.DFASafety.NativeSamples.Negative044.row08_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative045.row20.initial Agent104.DFASafety.NativeSamples.Negative045.row20.tail Agent104.DFASafety.NativeSamples.Negative045.row20_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative021.row15.initial Agent104.DFASafety.NativeSamples.Negative021.row15.tail Agent104.DFASafety.NativeSamples.Negative021.row15_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative045.row21.initial Agent104.DFASafety.NativeSamples.Negative045.row21.tail Agent104.DFASafety.NativeSamples.Negative045.row21_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative045.row22.initial Agent104.DFASafety.NativeSamples.Negative045.row22.tail Agent104.DFASafety.NativeSamples.Negative045.row22_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative045.row23.initial Agent104.DFASafety.NativeSamples.Negative045.row23.tail Agent104.DFASafety.NativeSamples.Negative045.row23_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative046.row08.initial Agent104.DFASafety.NativeSamples.Negative046.row08.tail Agent104.DFASafety.NativeSamples.Negative046.row08_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative046.row10.initial Agent104.DFASafety.NativeSamples.Negative046.row10.tail Agent104.DFASafety.NativeSamples.Negative046.row10_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative046.row04.initial Agent104.DFASafety.NativeSamples.Negative046.row04.tail Agent104.DFASafety.NativeSamples.Negative046.row04_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative046.row05.initial Agent104.DFASafety.NativeSamples.Negative046.row05.tail Agent104.DFASafety.NativeSamples.Negative046.row05_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative046.row06.initial Agent104.DFASafety.NativeSamples.Negative046.row06.tail Agent104.DFASafety.NativeSamples.Negative046.row06_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative046.row07.initial Agent104.DFASafety.NativeSamples.Negative046.row07.tail Agent104.DFASafety.NativeSamples.Negative046.row07_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative046.row11.initial Agent104.DFASafety.NativeSamples.Negative046.row11.tail Agent104.DFASafety.NativeSamples.Negative046.row11_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative046.row12.initial Agent104.DFASafety.NativeSamples.Negative046.row12.tail Agent104.DFASafety.NativeSamples.Negative046.row12_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative046.row13.initial Agent104.DFASafety.NativeSamples.Negative046.row13.tail Agent104.DFASafety.NativeSamples.Negative046.row13_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative046.row14.initial Agent104.DFASafety.NativeSamples.Negative046.row14.tail Agent104.DFASafety.NativeSamples.Negative046.row14_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative046.row17.initial Agent104.DFASafety.NativeSamples.Negative046.row17.tail Agent104.DFASafety.NativeSamples.Negative046.row17_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative046.row21.initial Agent104.DFASafety.NativeSamples.Negative046.row21.tail Agent104.DFASafety.NativeSamples.Negative046.row21_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative046.row23.initial Agent104.DFASafety.NativeSamples.Negative046.row23.tail Agent104.DFASafety.NativeSamples.Negative046.row23_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative047.row00.initial Agent104.DFASafety.NativeSamples.Negative047.row00.tail Agent104.DFASafety.NativeSamples.Negative047.row00_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative047.row01.initial Agent104.DFASafety.NativeSamples.Negative047.row01.tail Agent104.DFASafety.NativeSamples.Negative047.row01_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative047.row07.initial Agent104.DFASafety.NativeSamples.Negative047.row07.tail Agent104.DFASafety.NativeSamples.Negative047.row07_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative038.row09.initial Agent104.DFASafety.NativeSamples.Negative038.row09.tail Agent104.DFASafety.NativeSamples.Negative038.row09_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative010.row08.initial Agent104.DFASafety.NativeSamples.Negative010.row08.tail Agent104.DFASafety.NativeSamples.Negative010.row08_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative047.row04.initial Agent104.DFASafety.NativeSamples.Negative047.row04.tail Agent104.DFASafety.NativeSamples.Negative047.row04_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative047.row05.initial Agent104.DFASafety.NativeSamples.Negative047.row05.tail Agent104.DFASafety.NativeSamples.Negative047.row05_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative010.row09.initial Agent104.DFASafety.NativeSamples.Negative010.row09.tail Agent104.DFASafety.NativeSamples.Negative010.row09_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative047.row06.initial Agent104.DFASafety.NativeSamples.Negative047.row06.tail Agent104.DFASafety.NativeSamples.Negative047.row06_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative047.row16.initial Agent104.DFASafety.NativeSamples.Negative047.row16.tail Agent104.DFASafety.NativeSamples.Negative047.row16_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative047.row17.initial Agent104.DFASafety.NativeSamples.Negative047.row17.tail Agent104.DFASafety.NativeSamples.Negative047.row17_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative005.row02.initial Agent104.DFASafety.NativeSamples.Negative005.row02.tail Agent104.DFASafety.NativeSamples.Negative005.row02_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative047.row10.initial Agent104.DFASafety.NativeSamples.Negative047.row10.tail Agent104.DFASafety.NativeSamples.Negative047.row10_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative047.row11.initial Agent104.DFASafety.NativeSamples.Negative047.row11.tail Agent104.DFASafety.NativeSamples.Negative047.row11_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative047.row12.initial Agent104.DFASafety.NativeSamples.Negative047.row12.tail Agent104.DFASafety.NativeSamples.Negative047.row12_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative047.row14.initial Agent104.DFASafety.NativeSamples.Negative047.row14.tail Agent104.DFASafety.NativeSamples.Negative047.row14_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative010.row11.initial Agent104.DFASafety.NativeSamples.Negative010.row11.tail Agent104.DFASafety.NativeSamples.Negative010.row11_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative047.row15.initial Agent104.DFASafety.NativeSamples.Negative047.row15.tail Agent104.DFASafety.NativeSamples.Negative047.row15_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative047.row22.initial Agent104.DFASafety.NativeSamples.Negative047.row22.tail Agent104.DFASafety.NativeSamples.Negative047.row22_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative047.row18.initial Agent104.DFASafety.NativeSamples.Negative047.row18.tail Agent104.DFASafety.NativeSamples.Negative047.row18_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative047.row20.initial Agent104.DFASafety.NativeSamples.Negative047.row20.tail Agent104.DFASafety.NativeSamples.Negative047.row20_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative022.row07.initial Agent104.DFASafety.NativeSamples.Negative022.row07.tail Agent104.DFASafety.NativeSamples.Negative022.row07_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative047.row21.initial Agent104.DFASafety.NativeSamples.Negative047.row21.tail Agent104.DFASafety.NativeSamples.Negative047.row21_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative048.row06.initial Agent104.DFASafety.NativeSamples.Negative048.row06.tail Agent104.DFASafety.NativeSamples.Negative048.row06_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative048.row07.initial Agent104.DFASafety.NativeSamples.Negative048.row07.tail Agent104.DFASafety.NativeSamples.Negative048.row07_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative047.row23.initial Agent104.DFASafety.NativeSamples.Negative047.row23.tail Agent104.DFASafety.NativeSamples.Negative047.row23_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative048.row01.initial Agent104.DFASafety.NativeSamples.Negative048.row01.tail Agent104.DFASafety.NativeSamples.Negative048.row01_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative048.row03.initial Agent104.DFASafety.NativeSamples.Negative048.row03.tail Agent104.DFASafety.NativeSamples.Negative048.row03_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative048.row04.initial Agent104.DFASafety.NativeSamples.Negative048.row04.tail Agent104.DFASafety.NativeSamples.Negative048.row04_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative026.row20.initial Agent104.DFASafety.NativeSamples.Negative026.row20.tail Agent104.DFASafety.NativeSamples.Negative026.row20_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative022.row11.initial Agent104.DFASafety.NativeSamples.Negative022.row11.tail Agent104.DFASafety.NativeSamples.Negative022.row11_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative048.row05.initial Agent104.DFASafety.NativeSamples.Negative048.row05.tail Agent104.DFASafety.NativeSamples.Negative048.row05_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative048.row09.initial Agent104.DFASafety.NativeSamples.Negative048.row09.tail Agent104.DFASafety.NativeSamples.Negative048.row09_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative048.row10.initial Agent104.DFASafety.NativeSamples.Negative048.row10.tail Agent104.DFASafety.NativeSamples.Negative048.row10_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative048.row11.initial Agent104.DFASafety.NativeSamples.Negative048.row11.tail Agent104.DFASafety.NativeSamples.Negative048.row11_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative048.row12.initial Agent104.DFASafety.NativeSamples.Negative048.row12.tail Agent104.DFASafety.NativeSamples.Negative048.row12_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative048.row13.initial Agent104.DFASafety.NativeSamples.Negative048.row13.tail Agent104.DFASafety.NativeSamples.Negative048.row13_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative048.row14.initial Agent104.DFASafety.NativeSamples.Negative048.row14.tail Agent104.DFASafety.NativeSamples.Negative048.row14_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative048.row15.initial Agent104.DFASafety.NativeSamples.Negative048.row15.tail Agent104.DFASafety.NativeSamples.Negative048.row15_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative048.row16.initial Agent104.DFASafety.NativeSamples.Negative048.row16.tail Agent104.DFASafety.NativeSamples.Negative048.row16_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative048.row17.initial Agent104.DFASafety.NativeSamples.Negative048.row17.tail Agent104.DFASafety.NativeSamples.Negative048.row17_checked
  cases hw

theorem word_index_mem : ∀ j : Fin 64, wordAt (640 + j.val) ∈ words := by
  decide +kernel

#print axioms words_rejected
#print axioms word_index_mem
end Agent104.DFASafety.Native22CoreFacts.Base.Part10
