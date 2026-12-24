import P196.FoldedDFAMonitor.Native22CoreFacts.Data
import P196.FoldedDFAMonitor.NativeContinuation.Core
import P196.FoldedDFAMonitor.NativeSamples.Negative008
import P196.FoldedDFAMonitor.NativeSamples.Negative009
import P196.FoldedDFAMonitor.NativeSamples.Negative010
import P196.FoldedDFAMonitor.NativeSamples.Negative012
import P196.FoldedDFAMonitor.NativeSamples.Negative016
import P196.FoldedDFAMonitor.NativeSamples.Negative019
import P196.FoldedDFAMonitor.NativeSamples.Negative020
import P196.FoldedDFAMonitor.NativeSamples.Negative022
import P196.FoldedDFAMonitor.NativeSamples.Negative023
import P196.FoldedDFAMonitor.NativeSamples.Negative024
import P196.FoldedDFAMonitor.NativeSamples.Negative025
import P196.FoldedDFAMonitor.NativeSamples.Negative026
import P196.FoldedDFAMonitor.NativeSamples.Negative028
import P196.FoldedDFAMonitor.NativeSamples.Negative044
import P196.FoldedDFAMonitor.NativeSamples.Negative045
import P196.FoldedDFAMonitor.NativeSamples.Negative065
import P196.FoldedDFAMonitor.NativeSamples.Negative066
import P196.FoldedDFAMonitor.TwentyOneStateLowerBound.NegativeParts.Part01
import P196.FoldedDFAMonitor.TwentyOneStateLowerBound.NegativeParts.Part02
import P196.FoldedDFAMonitor.TwentyStateLowerBound.Checks

namespace Agent104.DFASafety.Native22CoreFacts.Base.Part06
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def words : List Word := [
  ⟨[2, 15, 2], some 10⟩,
  ⟨[2, 15, 2], none⟩,
  ⟨[2, 15, 3, 2], some 14⟩,
  ⟨[2, 15, 3, 2], some 16⟩,
  ⟨[2, 15, 3], some 0⟩,
  ⟨[2, 15, 3], some 2⟩,
  ⟨[2, 15, 3], some 4⟩,
  ⟨[2, 15, 3], some 10⟩,
  ⟨[2, 15, 3], some 14⟩,
  ⟨[2, 15, 3], none⟩,
  ⟨[2, 15, 7], some 0⟩,
  ⟨[2, 15, 9], some 14⟩,
  ⟨[2, 15, 9], none⟩,
  ⟨[2, 15], some 0⟩,
  ⟨[2, 15], some 2⟩,
  ⟨[2, 15], some 4⟩,
  ⟨[2, 15], some 8⟩,
  ⟨[2, 15], some 12⟩,
  ⟨[2, 15], some 14⟩,
  ⟨[2, 15], some 16⟩,
  ⟨[2, 15], some 18⟩,
  ⟨[2, 15], none⟩,
  ⟨[2, 17, 9, 1], some 14⟩,
  ⟨[2, 1], some 14⟩,
  ⟨[2, 2, 1], none⟩,
  ⟨[2, 2, 2, 6], some 8⟩,
  ⟨[2, 2, 6], some 12⟩,
  ⟨[2, 2, 7], some 14⟩,
  ⟨[2, 2], some 0⟩,
  ⟨[2, 2], some 2⟩,
  ⟨[2, 2], some 4⟩,
  ⟨[2, 2], some 10⟩,
  ⟨[2, 2], some 14⟩,
  ⟨[2, 2], some 18⟩,
  ⟨[2, 2], none⟩,
  ⟨[2, 3, 10], none⟩,
  ⟨[2, 3, 1], some 0⟩,
  ⟨[2, 3, 2], none⟩,
  ⟨[2, 3, 6], none⟩,
  ⟨[2, 3, 7], some 0⟩,
  ⟨[2, 3, 7], some 12⟩,
  ⟨[2, 3, 7], none⟩,
  ⟨[2, 3, 9], some 16⟩,
  ⟨[2, 3], some 0⟩,
  ⟨[2, 3], some 10⟩,
  ⟨[2, 3], some 16⟩,
  ⟨[2, 3], some 18⟩,
  ⟨[2, 3], none⟩,
  ⟨[2, 4, 7], some 0⟩,
  ⟨[2, 4], none⟩,
  ⟨[2, 5, 5], none⟩,
  ⟨[2, 5, 9], some 12⟩,
  ⟨[2, 6, 10], none⟩,
  ⟨[2, 6, 5], none⟩,
  ⟨[2, 6, 6], none⟩,
  ⟨[2, 6], some 10⟩,
  ⟨[2, 6], some 14⟩,
  ⟨[2, 6], some 16⟩,
  ⟨[2, 6], some 18⟩,
  ⟨[2, 7, 10], none⟩,
  ⟨[2, 7], some 0⟩,
  ⟨[2, 7], some 10⟩,
  ⟨[2, 7], some 16⟩,
  ⟨[2, 7], some 18⟩
]

theorem words_rejected {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) :
    ∀ w ∈ words, ¬ M.accepts w := by
  intro w hw
  change w ∈ [⟨[2, 15, 2], some 10⟩, ⟨[2, 15, 2], none⟩, ⟨[2, 15, 3, 2], some 14⟩, ⟨[2, 15, 3, 2], some 16⟩, ⟨[2, 15, 3], some 0⟩, ⟨[2, 15, 3], some 2⟩, ⟨[2, 15, 3], some 4⟩, ⟨[2, 15, 3], some 10⟩, ⟨[2, 15, 3], some 14⟩, ⟨[2, 15, 3], none⟩, ⟨[2, 15, 7], some 0⟩, ⟨[2, 15, 9], some 14⟩, ⟨[2, 15, 9], none⟩, ⟨[2, 15], some 0⟩, ⟨[2, 15], some 2⟩, ⟨[2, 15], some 4⟩, ⟨[2, 15], some 8⟩, ⟨[2, 15], some 12⟩, ⟨[2, 15], some 14⟩, ⟨[2, 15], some 16⟩, ⟨[2, 15], some 18⟩, ⟨[2, 15], none⟩, ⟨[2, 17, 9, 1], some 14⟩, ⟨[2, 1], some 14⟩, ⟨[2, 2, 1], none⟩, ⟨[2, 2, 2, 6], some 8⟩, ⟨[2, 2, 6], some 12⟩, ⟨[2, 2, 7], some 14⟩, ⟨[2, 2], some 0⟩, ⟨[2, 2], some 2⟩, ⟨[2, 2], some 4⟩, ⟨[2, 2], some 10⟩, ⟨[2, 2], some 14⟩, ⟨[2, 2], some 18⟩, ⟨[2, 2], none⟩, ⟨[2, 3, 10], none⟩, ⟨[2, 3, 1], some 0⟩, ⟨[2, 3, 2], none⟩, ⟨[2, 3, 6], none⟩, ⟨[2, 3, 7], some 0⟩, ⟨[2, 3, 7], some 12⟩, ⟨[2, 3, 7], none⟩, ⟨[2, 3, 9], some 16⟩, ⟨[2, 3], some 0⟩, ⟨[2, 3], some 10⟩, ⟨[2, 3], some 16⟩, ⟨[2, 3], some 18⟩, ⟨[2, 3], none⟩, ⟨[2, 4, 7], some 0⟩, ⟨[2, 4], none⟩, ⟨[2, 5, 5], none⟩, ⟨[2, 5, 9], some 12⟩, ⟨[2, 6, 10], none⟩, ⟨[2, 6, 5], none⟩, ⟨[2, 6, 6], none⟩, ⟨[2, 6], some 10⟩, ⟨[2, 6], some 14⟩, ⟨[2, 6], some 16⟩, ⟨[2, 6], some 18⟩, ⟨[2, 7, 10], none⟩, ⟨[2, 7], some 0⟩, ⟨[2, 7], some 10⟩, ⟨[2, 7], some 16⟩, ⟨[2, 7], some 18⟩] at hw
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part02.row56.initial Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part02.row56.tail Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part02.row56_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative022.row20.initial Agent104.DFASafety.NativeSamples.Negative022.row20.tail Agent104.DFASafety.NativeSamples.Negative022.row20_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative023.row00.initial Agent104.DFASafety.NativeSamples.Negative023.row00.tail Agent104.DFASafety.NativeSamples.Negative023.row00_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative023.row01.initial Agent104.DFASafety.NativeSamples.Negative023.row01.tail Agent104.DFASafety.NativeSamples.Negative023.row01_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative022.row21.initial Agent104.DFASafety.NativeSamples.Negative022.row21.tail Agent104.DFASafety.NativeSamples.Negative022.row21_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part01.row16.initial Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part01.row16.tail Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part01.row16_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part02.row54.initial Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part02.row54.tail Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part02.row54_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      (Agent104.DFASafety.TwentyStateLowerBound.certificate.negative ⟨49, by decide⟩).initial (Agent104.DFASafety.TwentyStateLowerBound.certificate.negative ⟨49, by decide⟩).tail (Agent104.DFASafety.TwentyStateLowerBound.negative_transitions_checked ⟨49, by decide⟩) _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative022.row22.initial Agent104.DFASafety.NativeSamples.Negative022.row22.tail Agent104.DFASafety.NativeSamples.Negative022.row22_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative022.row23.initial Agent104.DFASafety.NativeSamples.Negative022.row23.tail Agent104.DFASafety.NativeSamples.Negative022.row23_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative023.row06.initial Agent104.DFASafety.NativeSamples.Negative023.row06.tail Agent104.DFASafety.NativeSamples.Negative023.row06_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative065.row06.initial Agent104.DFASafety.NativeSamples.Negative065.row06.tail Agent104.DFASafety.NativeSamples.Negative065.row06_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative010.row11.initial Agent104.DFASafety.NativeSamples.Negative010.row11.tail Agent104.DFASafety.NativeSamples.Negative010.row11_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative022.row13.initial Agent104.DFASafety.NativeSamples.Negative022.row13.tail Agent104.DFASafety.NativeSamples.Negative022.row13_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative022.row14.initial Agent104.DFASafety.NativeSamples.Negative022.row14.tail Agent104.DFASafety.NativeSamples.Negative022.row14_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative010.row20.initial Agent104.DFASafety.NativeSamples.Negative010.row20.tail Agent104.DFASafety.NativeSamples.Negative010.row20_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      (Agent104.DFASafety.TwentyStateLowerBound.certificate.negative ⟨65, by decide⟩).initial (Agent104.DFASafety.TwentyStateLowerBound.certificate.negative ⟨65, by decide⟩).tail (Agent104.DFASafety.TwentyStateLowerBound.negative_transitions_checked ⟨65, by decide⟩) _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative022.row15.initial Agent104.DFASafety.NativeSamples.Negative022.row15.tail Agent104.DFASafety.NativeSamples.Negative022.row15_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative022.row16.initial Agent104.DFASafety.NativeSamples.Negative022.row16.tail Agent104.DFASafety.NativeSamples.Negative022.row16_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative022.row17.initial Agent104.DFASafety.NativeSamples.Negative022.row17.tail Agent104.DFASafety.NativeSamples.Negative022.row17_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative022.row18.initial Agent104.DFASafety.NativeSamples.Negative022.row18.tail Agent104.DFASafety.NativeSamples.Negative022.row18_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative022.row19.initial Agent104.DFASafety.NativeSamples.Negative022.row19.tail Agent104.DFASafety.NativeSamples.Negative022.row19_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative066.row23.initial Agent104.DFASafety.NativeSamples.Negative066.row23.tail Agent104.DFASafety.NativeSamples.Negative066.row23_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative020.row20.initial Agent104.DFASafety.NativeSamples.Negative020.row20.tail Agent104.DFASafety.NativeSamples.Negative020.row20_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      (Agent104.DFASafety.TwentyStateLowerBound.certificate.negative ⟨82, by decide⟩).initial (Agent104.DFASafety.TwentyStateLowerBound.certificate.negative ⟨82, by decide⟩).tail (Agent104.DFASafety.TwentyStateLowerBound.negative_transitions_checked ⟨82, by decide⟩) _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative066.row00.initial Agent104.DFASafety.NativeSamples.Negative066.row00.tail Agent104.DFASafety.NativeSamples.Negative066.row00_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative019.row15.initial Agent104.DFASafety.NativeSamples.Negative019.row15.tail Agent104.DFASafety.NativeSamples.Negative019.row15_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part02.row58.initial Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part02.row58.tail Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part02.row58_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative023.row18.initial Agent104.DFASafety.NativeSamples.Negative023.row18.tail Agent104.DFASafety.NativeSamples.Negative023.row18_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative023.row19.initial Agent104.DFASafety.NativeSamples.Negative023.row19.tail Agent104.DFASafety.NativeSamples.Negative023.row19_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative023.row20.initial Agent104.DFASafety.NativeSamples.Negative023.row20.tail Agent104.DFASafety.NativeSamples.Negative023.row20_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative023.row21.initial Agent104.DFASafety.NativeSamples.Negative023.row21.tail Agent104.DFASafety.NativeSamples.Negative023.row21_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative023.row22.initial Agent104.DFASafety.NativeSamples.Negative023.row22.tail Agent104.DFASafety.NativeSamples.Negative023.row22_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative024.row00.initial Agent104.DFASafety.NativeSamples.Negative024.row00.tail Agent104.DFASafety.NativeSamples.Negative024.row00_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative024.row01.initial Agent104.DFASafety.NativeSamples.Negative024.row01.tail Agent104.DFASafety.NativeSamples.Negative024.row01_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      (Agent104.DFASafety.TwentyStateLowerBound.certificate.negative ⟨65, by decide⟩).initial (Agent104.DFASafety.TwentyStateLowerBound.certificate.negative ⟨65, by decide⟩).tail (Agent104.DFASafety.TwentyStateLowerBound.negative_transitions_checked ⟨65, by decide⟩) _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative009.row18.initial Agent104.DFASafety.NativeSamples.Negative009.row18.tail Agent104.DFASafety.NativeSamples.Negative009.row18_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative024.row11.initial Agent104.DFASafety.NativeSamples.Negative024.row11.tail Agent104.DFASafety.NativeSamples.Negative024.row11_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative012.row00.initial Agent104.DFASafety.NativeSamples.Negative012.row00.tail Agent104.DFASafety.NativeSamples.Negative012.row00_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative024.row12.initial Agent104.DFASafety.NativeSamples.Negative024.row12.tail Agent104.DFASafety.NativeSamples.Negative024.row12_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative028.row13.initial Agent104.DFASafety.NativeSamples.Negative028.row13.tail Agent104.DFASafety.NativeSamples.Negative028.row13_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative024.row13.initial Agent104.DFASafety.NativeSamples.Negative024.row13.tail Agent104.DFASafety.NativeSamples.Negative024.row13_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative028.row12.initial Agent104.DFASafety.NativeSamples.Negative028.row12.tail Agent104.DFASafety.NativeSamples.Negative028.row12_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative024.row03.initial Agent104.DFASafety.NativeSamples.Negative024.row03.tail Agent104.DFASafety.NativeSamples.Negative024.row03_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative024.row07.initial Agent104.DFASafety.NativeSamples.Negative024.row07.tail Agent104.DFASafety.NativeSamples.Negative024.row07_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative024.row08.initial Agent104.DFASafety.NativeSamples.Negative024.row08.tail Agent104.DFASafety.NativeSamples.Negative024.row08_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative024.row09.initial Agent104.DFASafety.NativeSamples.Negative024.row09.tail Agent104.DFASafety.NativeSamples.Negative024.row09_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative024.row10.initial Agent104.DFASafety.NativeSamples.Negative024.row10.tail Agent104.DFASafety.NativeSamples.Negative024.row10_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative025.row01.initial Agent104.DFASafety.NativeSamples.Negative025.row01.tail Agent104.DFASafety.NativeSamples.Negative025.row01_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative024.row21.initial Agent104.DFASafety.NativeSamples.Negative024.row21.tail Agent104.DFASafety.NativeSamples.Negative024.row21_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative044.row20.initial Agent104.DFASafety.NativeSamples.Negative044.row20.tail Agent104.DFASafety.NativeSamples.Negative044.row20_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative008.row05.initial Agent104.DFASafety.NativeSamples.Negative008.row05.tail Agent104.DFASafety.NativeSamples.Negative008.row05_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative023.row07.initial Agent104.DFASafety.NativeSamples.Negative023.row07.tail Agent104.DFASafety.NativeSamples.Negative023.row07_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative025.row19.initial Agent104.DFASafety.NativeSamples.Negative025.row19.tail Agent104.DFASafety.NativeSamples.Negative025.row19_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative025.row20.initial Agent104.DFASafety.NativeSamples.Negative025.row20.tail Agent104.DFASafety.NativeSamples.Negative025.row20_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative025.row12.initial Agent104.DFASafety.NativeSamples.Negative025.row12.tail Agent104.DFASafety.NativeSamples.Negative025.row12_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative025.row13.initial Agent104.DFASafety.NativeSamples.Negative025.row13.tail Agent104.DFASafety.NativeSamples.Negative025.row13_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative025.row14.initial Agent104.DFASafety.NativeSamples.Negative025.row14.tail Agent104.DFASafety.NativeSamples.Negative025.row14_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative025.row15.initial Agent104.DFASafety.NativeSamples.Negative025.row15.tail Agent104.DFASafety.NativeSamples.Negative025.row15_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative045.row14.initial Agent104.DFASafety.NativeSamples.Negative045.row14.tail Agent104.DFASafety.NativeSamples.Negative045.row14_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative025.row23.initial Agent104.DFASafety.NativeSamples.Negative025.row23.tail Agent104.DFASafety.NativeSamples.Negative025.row23_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs
      Agent104.DFASafety.NativeSamples.Negative016.row19.initial Agent104.DFASafety.NativeSamples.Negative016.row19.tail Agent104.DFASafety.NativeSamples.Negative016.row19_checked _ (by decide +kernel)
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative026.row03.initial Agent104.DFASafety.NativeSamples.Negative026.row03.tail Agent104.DFASafety.NativeSamples.Negative026.row03_checked
  rcases List.mem_cons.mp hw with h | hw
  · subst w
    exact badChain_rejected M hc hs Agent104.DFASafety.NativeSamples.Negative026.row04.initial Agent104.DFASafety.NativeSamples.Negative026.row04.tail Agent104.DFASafety.NativeSamples.Negative026.row04_checked
  cases hw

theorem word_index_mem : ∀ j : Fin 64, wordAt (384 + j.val) ∈ words := by
  decide +kernel

#print axioms words_rejected
#print axioms word_index_mem
end Agent104.DFASafety.Native22CoreFacts.Base.Part06
