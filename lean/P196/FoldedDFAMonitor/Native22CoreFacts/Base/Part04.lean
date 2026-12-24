import P196.FoldedDFAMonitor.Native22CoreFacts.Data
import P196.FoldedDFAMonitor.NativeContinuation.Core
import P196.FoldedDFAMonitor.NativeSamples.Negative003
import P196.FoldedDFAMonitor.NativeSamples.Negative004
import P196.FoldedDFAMonitor.NativeSamples.Negative005
import P196.FoldedDFAMonitor.NativeSamples.Negative006
import P196.FoldedDFAMonitor.NativeSamples.Negative013
import P196.FoldedDFAMonitor.NativeSamples.Negative016
import P196.FoldedDFAMonitor.NativeSamples.Negative017
import P196.FoldedDFAMonitor.NativeSamples.Negative018
import P196.FoldedDFAMonitor.NativeSamples.Negative029
import P196.FoldedDFAMonitor.NativeSamples.Negative030
import P196.FoldedDFAMonitor.NativeSamples.Negative032
import P196.FoldedDFAMonitor.NativeSamples.Negative049
import P196.FoldedDFAMonitor.NativeSamples.Negative050
import P196.FoldedDFAMonitor.NativeSamples.Negative051
import P196.FoldedDFAMonitor.NativeSamples.Negative054
import P196.FoldedDFAMonitor.NativeSamples.Negative057
import P196.FoldedDFAMonitor.TwentyOneStateLowerBound.NegativeParts.Part01
import P196.FoldedDFAMonitor.TwentyOneStateLowerBound.NegativeParts.Part02
import P196.FoldedDFAMonitor.TwentyStateLowerBound.Checks

namespace Agent104.DFASafety.Native22CoreFacts.Base.Part04
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def words : List Word := [
  ⟨[13, 11], some 14⟩,
  ⟨[13, 11], none⟩,
  ⟨[13, 13], some 14⟩,
  ⟨[13, 13], some 18⟩,
  ⟨[13, 13], none⟩,
  ⟨[13, 14], some 14⟩,
  ⟨[13, 1], some 14⟩,
  ⟨[13, 1], none⟩,
  ⟨[13, 2], some 10⟩,
  ⟨[13, 2], some 14⟩,
  ⟨[13, 2], some 18⟩,
  ⟨[13, 2], none⟩,
  ⟨[13, 3], some 10⟩,
  ⟨[13, 4], some 14⟩,
  ⟨[13, 5], some 14⟩,
  ⟨[13, 5], some 18⟩,
  ⟨[13, 5], none⟩,
  ⟨[13, 6], some 14⟩,
  ⟨[13, 7], some 10⟩,
  ⟨[13, 7], some 14⟩,
  ⟨[13, 8], some 18⟩,
  ⟨[13, 9], some 0⟩,
  ⟨[13, 9], some 8⟩,
  ⟨[13, 9], some 10⟩,
  ⟨[13, 9], some 12⟩,
  ⟨[13, 9], some 14⟩,
  ⟨[13, 9], some 18⟩,
  ⟨[13, 9], none⟩,
  ⟨[13], some 0⟩,
  ⟨[13], some 2⟩,
  ⟨[13], some 4⟩,
  ⟨[13], some 6⟩,
  ⟨[13], some 8⟩,
  ⟨[13], some 10⟩,
  ⟨[13], some 12⟩,
  ⟨[13], some 14⟩,
  ⟨[13], some 16⟩,
  ⟨[13], some 18⟩,
  ⟨[13], none⟩,
  ⟨[14, 7], some 0⟩,
  ⟨[14], some 0⟩,
  ⟨[14], some 4⟩,
  ⟨[14], some 10⟩,
  ⟨[14], some 14⟩,
  ⟨[14], some 16⟩,
  ⟨[14], some 18⟩,
  ⟨[14], none⟩,
  ⟨[15, 13], some 10⟩,
  ⟨[15, 13], some 18⟩,
  ⟨[15, 13], none⟩,
  ⟨[15, 2], none⟩,
  ⟨[15, 4], some 14⟩,
  ⟨[15, 9], some 0⟩,
  ⟨[15, 9], some 10⟩,
  ⟨[15, 9], some 12⟩,
  ⟨[15, 9], some 16⟩,
  ⟨[15, 9], some 18⟩,
  ⟨[15, 9], none⟩,
  ⟨[15], some 0⟩,
  ⟨[15], some 2⟩,
  ⟨[15], some 4⟩,
  ⟨[15], some 6⟩,
  ⟨[15], some 8⟩,
  ⟨[15], some 10⟩
]

theorem words_rejected {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) :
    ∀ w ∈ words, ¬ M.accepts w := by
  intro w hw
  change w ∈ [⟨[13, 11], some 14⟩, ⟨[13, 11], none⟩, ⟨[13, 13], some 14⟩, ⟨[13, 13], some 18⟩, ⟨[13, 13], none⟩, ⟨[13, 14], some 14⟩, ⟨[13, 1], some 14⟩, ⟨[13, 1], none⟩, ⟨[13, 2], some 10⟩, ⟨[13, 2], some 14⟩, ⟨[13, 2], some 18⟩, ⟨[13, 2], none⟩, ⟨[13, 3], some 10⟩, ⟨[13, 4], some 14⟩, ⟨[13, 5], some 14⟩, ⟨[13, 5], some 18⟩, ⟨[13, 5], none⟩, ⟨[13, 6], some 14⟩, ⟨[13, 7], some 10⟩, ⟨[13, 7], some 14⟩, ⟨[13, 8], some 18⟩, ⟨[13, 9], some 0⟩, ⟨[13, 9], some 8⟩, ⟨[13, 9], some 10⟩, ⟨[13, 9], some 12⟩, ⟨[13, 9], some 14⟩, ⟨[13, 9], some 18⟩, ⟨[13, 9], none⟩, ⟨[13], some 0⟩, ⟨[13], some 2⟩, ⟨[13], some 4⟩, ⟨[13], some 6⟩, ⟨[13], some 8⟩, ⟨[13], some 10⟩, ⟨[13], some 12⟩, ⟨[13], some 14⟩, ⟨[13], some 16⟩, ⟨[13], some 18⟩, ⟨[13], none⟩, ⟨[14, 7], some 0⟩, ⟨[14], some 0⟩, ⟨[14], some 4⟩, ⟨[14], some 10⟩, ⟨[14], some 14⟩, ⟨[14], some 16⟩, ⟨[14], some 18⟩, ⟨[14], none⟩, ⟨[15, 13], some 10⟩, ⟨[15, 13], some 18⟩, ⟨[15, 13], none⟩, ⟨[15, 2], none⟩, ⟨[15, 4], some 14⟩, ⟨[15, 9], some 0⟩, ⟨[15, 9], some 10⟩, ⟨[15, 9], some 12⟩, ⟨[15, 9], some 16⟩, ⟨[15, 9], some 18⟩, ⟨[15, 9], none⟩, ⟨[15], some 0⟩, ⟨[15], some 2⟩, ⟨[15], some 4⟩, ⟨[15], some 6⟩, ⟨[15], some 8⟩, ⟨[15], some 10⟩] at hw
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative004.row02.initial Agent104.DFASafety.NativeSamples.Negative004.row02.tail Agent104.DFASafety.NativeSamples.Negative004.row02_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative017.row14.initial Agent104.DFASafety.NativeSamples.Negative017.row14.tail Agent104.DFASafety.NativeSamples.Negative017.row14_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative051.row05.initial Agent104.DFASafety.NativeSamples.Negative051.row05.tail Agent104.DFASafety.NativeSamples.Negative051.row05_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative051.row06.initial Agent104.DFASafety.NativeSamples.Negative051.row06.tail Agent104.DFASafety.NativeSamples.Negative051.row06_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative051.row07.initial Agent104.DFASafety.NativeSamples.Negative051.row07.tail Agent104.DFASafety.NativeSamples.Negative051.row07_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part02.row42.initial Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part02.row42.tail Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part02.row42_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative049.row13.initial Agent104.DFASafety.NativeSamples.Negative049.row13.tail Agent104.DFASafety.NativeSamples.Negative049.row13_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative013.row05.initial Agent104.DFASafety.NativeSamples.Negative013.row05.tail Agent104.DFASafety.NativeSamples.Negative013.row05_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative032.row12.initial Agent104.DFASafety.NativeSamples.Negative032.row12.tail Agent104.DFASafety.NativeSamples.Negative032.row12_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative049.row17.initial Agent104.DFASafety.NativeSamples.Negative049.row17.tail Agent104.DFASafety.NativeSamples.Negative049.row17_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative003.row12.initial Agent104.DFASafety.NativeSamples.Negative003.row12.tail Agent104.DFASafety.NativeSamples.Negative003.row12_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part01.row38.initial Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part01.row38.tail Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part01.row38_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative049.row21.initial Agent104.DFASafety.NativeSamples.Negative049.row21.tail Agent104.DFASafety.NativeSamples.Negative049.row21_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative050.row02.initial Agent104.DFASafety.NativeSamples.Negative050.row02.tail Agent104.DFASafety.NativeSamples.Negative050.row02_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative050.row04.initial Agent104.DFASafety.NativeSamples.Negative050.row04.tail Agent104.DFASafety.NativeSamples.Negative050.row04_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative050.row05.initial Agent104.DFASafety.NativeSamples.Negative050.row05.tail Agent104.DFASafety.NativeSamples.Negative050.row05_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative017.row09.initial Agent104.DFASafety.NativeSamples.Negative017.row09.tail Agent104.DFASafety.NativeSamples.Negative017.row09_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative050.row09.initial Agent104.DFASafety.NativeSamples.Negative050.row09.tail Agent104.DFASafety.NativeSamples.Negative050.row09_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative017.row19.initial Agent104.DFASafety.NativeSamples.Negative017.row19.tail Agent104.DFASafety.NativeSamples.Negative017.row19_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative003.row18.initial Agent104.DFASafety.NativeSamples.Negative003.row18.tail Agent104.DFASafety.NativeSamples.Negative003.row18_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative050.row15.initial Agent104.DFASafety.NativeSamples.Negative050.row15.tail Agent104.DFASafety.NativeSamples.Negative050.row15_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative054.row03.initial Agent104.DFASafety.NativeSamples.Negative054.row03.tail Agent104.DFASafety.NativeSamples.Negative054.row03_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative054.row04.initial Agent104.DFASafety.NativeSamples.Negative054.row04.tail Agent104.DFASafety.NativeSamples.Negative054.row04_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      (Agent104.DFASafety.TwentyStateLowerBound.certificate.negative ⟨76, by decide⟩).initial (Agent104.DFASafety.TwentyStateLowerBound.certificate.negative ⟨76, by decide⟩).tail (Agent104.DFASafety.TwentyStateLowerBound.negative_transitions_checked ⟨76, by decide⟩) _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative003.row08.initial Agent104.DFASafety.NativeSamples.Negative003.row08.tail Agent104.DFASafety.NativeSamples.Negative003.row08_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative057.row12.initial Agent104.DFASafety.NativeSamples.Negative057.row12.tail Agent104.DFASafety.NativeSamples.Negative057.row12_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative050.row17.initial Agent104.DFASafety.NativeSamples.Negative050.row17.tail Agent104.DFASafety.NativeSamples.Negative050.row17_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative017.row10.initial Agent104.DFASafety.NativeSamples.Negative017.row10.tail Agent104.DFASafety.NativeSamples.Negative017.row10_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative016.row00.initial Agent104.DFASafety.NativeSamples.Negative016.row00.tail Agent104.DFASafety.NativeSamples.Negative016.row00_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative016.row01.initial Agent104.DFASafety.NativeSamples.Negative016.row01.tail Agent104.DFASafety.NativeSamples.Negative016.row01_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative016.row02.initial Agent104.DFASafety.NativeSamples.Negative016.row02.tail Agent104.DFASafety.NativeSamples.Negative016.row02_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative016.row03.initial Agent104.DFASafety.NativeSamples.Negative016.row03.tail Agent104.DFASafety.NativeSamples.Negative016.row03_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative016.row04.initial Agent104.DFASafety.NativeSamples.Negative016.row04.tail Agent104.DFASafety.NativeSamples.Negative016.row04_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative016.row05.initial Agent104.DFASafety.NativeSamples.Negative016.row05.tail Agent104.DFASafety.NativeSamples.Negative016.row05_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative016.row06.initial Agent104.DFASafety.NativeSamples.Negative016.row06.tail Agent104.DFASafety.NativeSamples.Negative016.row06_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative016.row07.initial Agent104.DFASafety.NativeSamples.Negative016.row07.tail Agent104.DFASafety.NativeSamples.Negative016.row07_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative016.row08.initial Agent104.DFASafety.NativeSamples.Negative016.row08.tail Agent104.DFASafety.NativeSamples.Negative016.row08_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative016.row09.initial Agent104.DFASafety.NativeSamples.Negative016.row09.tail Agent104.DFASafety.NativeSamples.Negative016.row09_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative016.row10.initial Agent104.DFASafety.NativeSamples.Negative016.row10.tail Agent104.DFASafety.NativeSamples.Negative016.row10_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative004.row19.initial Agent104.DFASafety.NativeSamples.Negative004.row19.tail Agent104.DFASafety.NativeSamples.Negative004.row19_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative016.row11.initial Agent104.DFASafety.NativeSamples.Negative016.row11.tail Agent104.DFASafety.NativeSamples.Negative016.row11_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative016.row13.initial Agent104.DFASafety.NativeSamples.Negative016.row13.tail Agent104.DFASafety.NativeSamples.Negative016.row13_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative016.row16.initial Agent104.DFASafety.NativeSamples.Negative016.row16.tail Agent104.DFASafety.NativeSamples.Negative016.row16_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative016.row18.initial Agent104.DFASafety.NativeSamples.Negative016.row18.tail Agent104.DFASafety.NativeSamples.Negative016.row18_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative016.row19.initial Agent104.DFASafety.NativeSamples.Negative016.row19.tail Agent104.DFASafety.NativeSamples.Negative016.row19_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative016.row20.initial Agent104.DFASafety.NativeSamples.Negative016.row20.tail Agent104.DFASafety.NativeSamples.Negative016.row20_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative016.row21.initial Agent104.DFASafety.NativeSamples.Negative016.row21.tail Agent104.DFASafety.NativeSamples.Negative016.row21_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative030.row07.initial Agent104.DFASafety.NativeSamples.Negative030.row07.tail Agent104.DFASafety.NativeSamples.Negative030.row07_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative030.row08.initial Agent104.DFASafety.NativeSamples.Negative030.row08.tail Agent104.DFASafety.NativeSamples.Negative030.row08_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative018.row01.initial Agent104.DFASafety.NativeSamples.Negative018.row01.tail Agent104.DFASafety.NativeSamples.Negative018.row01_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative017.row02.initial Agent104.DFASafety.NativeSamples.Negative017.row02.tail Agent104.DFASafety.NativeSamples.Negative017.row02_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative006.row02.initial Agent104.DFASafety.NativeSamples.Negative006.row02.tail Agent104.DFASafety.NativeSamples.Negative006.row02_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative029.row13.initial Agent104.DFASafety.NativeSamples.Negative029.row13.tail Agent104.DFASafety.NativeSamples.Negative029.row13_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative006.row08.initial Agent104.DFASafety.NativeSamples.Negative006.row08.tail Agent104.DFASafety.NativeSamples.Negative006.row08_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative004.row11.initial Agent104.DFASafety.NativeSamples.Negative004.row11.tail Agent104.DFASafety.NativeSamples.Negative004.row11_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative005.row11.initial Agent104.DFASafety.NativeSamples.Negative005.row11.tail Agent104.DFASafety.NativeSamples.Negative005.row11_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative030.row04.initial Agent104.DFASafety.NativeSamples.Negative030.row04.tail Agent104.DFASafety.NativeSamples.Negative030.row04_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative018.row00.initial Agent104.DFASafety.NativeSamples.Negative018.row00.tail Agent104.DFASafety.NativeSamples.Negative018.row00_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative017.row06.initial Agent104.DFASafety.NativeSamples.Negative017.row06.tail Agent104.DFASafety.NativeSamples.Negative017.row06_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative017.row07.initial Agent104.DFASafety.NativeSamples.Negative017.row07.tail Agent104.DFASafety.NativeSamples.Negative017.row07_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative017.row08.initial Agent104.DFASafety.NativeSamples.Negative017.row08.tail Agent104.DFASafety.NativeSamples.Negative017.row08_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative017.row09.initial Agent104.DFASafety.NativeSamples.Negative017.row09.tail Agent104.DFASafety.NativeSamples.Negative017.row09_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative017.row10.initial Agent104.DFASafety.NativeSamples.Negative017.row10.tail Agent104.DFASafety.NativeSamples.Negative017.row10_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative017.row11.initial Agent104.DFASafety.NativeSamples.Negative017.row11.tail Agent104.DFASafety.NativeSamples.Negative017.row11_checked
  cases hw

theorem word_index_mem : ∀ j : Fin 64, wordAt (256 + j.val) ∈ words := by
  decide +kernel

#print axioms words_rejected
#print axioms word_index_mem
end Agent104.DFASafety.Native22CoreFacts.Base.Part04
