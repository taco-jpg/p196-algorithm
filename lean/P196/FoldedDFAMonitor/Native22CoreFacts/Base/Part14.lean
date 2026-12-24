import P196.FoldedDFAMonitor.Native22CoreFacts.Data
import P196.FoldedDFAMonitor.NativeContinuation.Core
import P196.FoldedDFAMonitor.NativeSamples.Negative000
import P196.FoldedDFAMonitor.NativeSamples.Negative031
import P196.FoldedDFAMonitor.NativeSamples.Negative036
import P196.FoldedDFAMonitor.NativeSamples.Negative037
import P196.FoldedDFAMonitor.NativeSamples.Negative043
import P196.FoldedDFAMonitor.NativeSamples.Negative050
import P196.FoldedDFAMonitor.NativeSamples.Negative067
import P196.FoldedDFAMonitor.NativeSamples.Negative068

namespace Agent104.DFASafety.Native22CoreFacts.Base.Part14
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def words : List Word := [
  ⟨[9, 7], some 0⟩,
  ⟨[9, 7], some 10⟩,
  ⟨[9, 7], some 14⟩,
  ⟨[9, 7], some 18⟩,
  ⟨[9, 7], none⟩,
  ⟨[9, 8, 5], none⟩,
  ⟨[9, 8], some 10⟩,
  ⟨[9, 8], none⟩,
  ⟨[9, 9, 1], none⟩,
  ⟨[9, 9, 3], none⟩,
  ⟨[9, 9, 7], none⟩,
  ⟨[9, 9, 9], none⟩,
  ⟨[9, 9], some 0⟩,
  ⟨[9, 9], some 4⟩,
  ⟨[9, 9], some 10⟩,
  ⟨[9, 9], some 14⟩,
  ⟨[9, 9], some 16⟩,
  ⟨[9, 9], some 18⟩,
  ⟨[9, 9], none⟩,
  ⟨[9], some 0⟩,
  ⟨[9], some 2⟩,
  ⟨[9], some 4⟩,
  ⟨[9], some 6⟩,
  ⟨[9], some 8⟩,
  ⟨[9], some 10⟩,
  ⟨[9], some 12⟩,
  ⟨[9], some 14⟩,
  ⟨[9], some 16⟩,
  ⟨[9], some 18⟩,
  ⟨[9], none⟩,
  ⟨[], some 2⟩,
  ⟨[], some 4⟩,
  ⟨[], some 6⟩,
  ⟨[], some 8⟩,
  ⟨[], some 10⟩,
  ⟨[], some 12⟩,
  ⟨[], some 14⟩,
  ⟨[], some 16⟩,
  ⟨[], some 18⟩
]

theorem words_rejected {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) :
    ∀ w ∈ words, ¬ M.accepts w := by
  intro w hw
  change w ∈ [⟨[9, 7], some 0⟩, ⟨[9, 7], some 10⟩, ⟨[9, 7], some 14⟩, ⟨[9, 7], some 18⟩, ⟨[9, 7], none⟩, ⟨[9, 8, 5], none⟩, ⟨[9, 8], some 10⟩, ⟨[9, 8], none⟩, ⟨[9, 9, 1], none⟩, ⟨[9, 9, 3], none⟩, ⟨[9, 9, 7], none⟩, ⟨[9, 9, 9], none⟩, ⟨[9, 9], some 0⟩, ⟨[9, 9], some 4⟩, ⟨[9, 9], some 10⟩, ⟨[9, 9], some 14⟩, ⟨[9, 9], some 16⟩, ⟨[9, 9], some 18⟩, ⟨[9, 9], none⟩, ⟨[9], some 0⟩, ⟨[9], some 2⟩, ⟨[9], some 4⟩, ⟨[9], some 6⟩, ⟨[9], some 8⟩, ⟨[9], some 10⟩, ⟨[9], some 12⟩, ⟨[9], some 14⟩, ⟨[9], some 16⟩, ⟨[9], some 18⟩, ⟨[9], none⟩, ⟨[], some 2⟩, ⟨[], some 4⟩, ⟨[], some 6⟩, ⟨[], some 8⟩, ⟨[], some 10⟩, ⟨[], some 12⟩, ⟨[], some 14⟩, ⟨[], some 16⟩, ⟨[], some 18⟩] at hw
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative067.row12.initial Agent104.DFASafety.NativeSamples.Negative067.row12.tail Agent104.DFASafety.NativeSamples.Negative067.row12_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative036.row21.initial Agent104.DFASafety.NativeSamples.Negative036.row21.tail Agent104.DFASafety.NativeSamples.Negative036.row21_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative067.row14.initial Agent104.DFASafety.NativeSamples.Negative067.row14.tail Agent104.DFASafety.NativeSamples.Negative067.row14_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative037.row00.initial Agent104.DFASafety.NativeSamples.Negative037.row00.tail Agent104.DFASafety.NativeSamples.Negative037.row00_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative067.row15.initial Agent104.DFASafety.NativeSamples.Negative067.row15.tail Agent104.DFASafety.NativeSamples.Negative067.row15_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative067.row19.initial Agent104.DFASafety.NativeSamples.Negative067.row19.tail Agent104.DFASafety.NativeSamples.Negative067.row19_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative067.row16.initial Agent104.DFASafety.NativeSamples.Negative067.row16.tail Agent104.DFASafety.NativeSamples.Negative067.row16_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative067.row17.initial Agent104.DFASafety.NativeSamples.Negative067.row17.tail Agent104.DFASafety.NativeSamples.Negative067.row17_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative050.row04.initial Agent104.DFASafety.NativeSamples.Negative050.row04.tail Agent104.DFASafety.NativeSamples.Negative050.row04_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative031.row00.initial Agent104.DFASafety.NativeSamples.Negative031.row00.tail Agent104.DFASafety.NativeSamples.Negative031.row00_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative036.row10.initial Agent104.DFASafety.NativeSamples.Negative036.row10.tail Agent104.DFASafety.NativeSamples.Negative036.row10_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative050.row05.initial Agent104.DFASafety.NativeSamples.Negative050.row05.tail Agent104.DFASafety.NativeSamples.Negative050.row05_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative067.row21.initial Agent104.DFASafety.NativeSamples.Negative067.row21.tail Agent104.DFASafety.NativeSamples.Negative067.row21_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative067.row23.initial Agent104.DFASafety.NativeSamples.Negative067.row23.tail Agent104.DFASafety.NativeSamples.Negative067.row23_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative037.row03.initial Agent104.DFASafety.NativeSamples.Negative037.row03.tail Agent104.DFASafety.NativeSamples.Negative037.row03_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative037.row04.initial Agent104.DFASafety.NativeSamples.Negative037.row04.tail Agent104.DFASafety.NativeSamples.Negative037.row04_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative043.row02.initial Agent104.DFASafety.NativeSamples.Negative043.row02.tail Agent104.DFASafety.NativeSamples.Negative043.row02_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative037.row05.initial Agent104.DFASafety.NativeSamples.Negative037.row05.tail Agent104.DFASafety.NativeSamples.Negative037.row05_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative068.row00.initial Agent104.DFASafety.NativeSamples.Negative068.row00.tail Agent104.DFASafety.NativeSamples.Negative068.row00_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative068.row02.initial Agent104.DFASafety.NativeSamples.Negative068.row02.tail Agent104.DFASafety.NativeSamples.Negative068.row02_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative068.row03.initial Agent104.DFASafety.NativeSamples.Negative068.row03.tail Agent104.DFASafety.NativeSamples.Negative068.row03_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative068.row04.initial Agent104.DFASafety.NativeSamples.Negative068.row04.tail Agent104.DFASafety.NativeSamples.Negative068.row04_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative068.row05.initial Agent104.DFASafety.NativeSamples.Negative068.row05.tail Agent104.DFASafety.NativeSamples.Negative068.row05_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative068.row06.initial Agent104.DFASafety.NativeSamples.Negative068.row06.tail Agent104.DFASafety.NativeSamples.Negative068.row06_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative068.row07.initial Agent104.DFASafety.NativeSamples.Negative068.row07.tail Agent104.DFASafety.NativeSamples.Negative068.row07_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative068.row08.initial Agent104.DFASafety.NativeSamples.Negative068.row08.tail Agent104.DFASafety.NativeSamples.Negative068.row08_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative068.row09.initial Agent104.DFASafety.NativeSamples.Negative068.row09.tail Agent104.DFASafety.NativeSamples.Negative068.row09_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative068.row10.initial Agent104.DFASafety.NativeSamples.Negative068.row10.tail Agent104.DFASafety.NativeSamples.Negative068.row10_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative068.row11.initial Agent104.DFASafety.NativeSamples.Negative068.row11.tail Agent104.DFASafety.NativeSamples.Negative068.row11_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative068.row12.initial Agent104.DFASafety.NativeSamples.Negative068.row12.tail Agent104.DFASafety.NativeSamples.Negative068.row12_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative000.row00.initial Agent104.DFASafety.NativeSamples.Negative000.row00.tail Agent104.DFASafety.NativeSamples.Negative000.row00_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative000.row01.initial Agent104.DFASafety.NativeSamples.Negative000.row01.tail Agent104.DFASafety.NativeSamples.Negative000.row01_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative000.row02.initial Agent104.DFASafety.NativeSamples.Negative000.row02.tail Agent104.DFASafety.NativeSamples.Negative000.row02_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative000.row03.initial Agent104.DFASafety.NativeSamples.Negative000.row03.tail Agent104.DFASafety.NativeSamples.Negative000.row03_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative000.row04.initial Agent104.DFASafety.NativeSamples.Negative000.row04.tail Agent104.DFASafety.NativeSamples.Negative000.row04_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative000.row05.initial Agent104.DFASafety.NativeSamples.Negative000.row05.tail Agent104.DFASafety.NativeSamples.Negative000.row05_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative000.row06.initial Agent104.DFASafety.NativeSamples.Negative000.row06.tail Agent104.DFASafety.NativeSamples.Negative000.row06_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative000.row07.initial Agent104.DFASafety.NativeSamples.Negative000.row07.tail Agent104.DFASafety.NativeSamples.Negative000.row07_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative000.row08.initial Agent104.DFASafety.NativeSamples.Negative000.row08.tail Agent104.DFASafety.NativeSamples.Negative000.row08_checked
  cases hw

theorem word_index_mem : ∀ j : Fin 39, wordAt (896 + j.val) ∈ words := by
  decide +kernel

#print axioms words_rejected
#print axioms word_index_mem
end Agent104.DFASafety.Native22CoreFacts.Base.Part14
