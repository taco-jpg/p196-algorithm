import P196.FoldedDFAMonitor.ActualPositiveSamples.Collection
import P196.FoldedDFAMonitor.Native22CoreFacts.Data
import P196.FoldedDFAMonitor.NativeSamples.Edges010
import P196.FoldedDFAMonitor.NativeSamples.Edges022
import P196.FoldedDFAMonitor.NativeSamples.Edges023
import P196.FoldedDFAMonitor.NativeSamples.Edges029
import P196.FoldedDFAMonitor.NativeSamples.Edges033
import P196.FoldedDFAMonitor.NativeSamples.Edges034

namespace Agent104.DFASafety.Native22CoreFacts
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem selected_positive_words_mem :
    ∀ w ∈ selectedPositiveWords, w ∈ ActualPositiveSamples.saved31Words := by
  decide +kernel

theorem selected_positive_words_accepted {N : Nat} (M : DFA N) (hc : Closed M)
    (hseed : M.accepts ⟨[7], some 18⟩) : ∀ w ∈ selectedPositiveWords, M.accepts w := by
  intro w hw
  exact ActualPositiveSamples.saved31Words_accepted M hc hseed w (selected_positive_words_mem w hw)

private theorem physical00 : Ready ⟨[1, 2, 6], some 18⟩ ∧ stepWord ⟨[1, 2, 6], some 18⟩ = ⟨[2, 4, 13], some 16⟩ := by
  decide +kernel

private theorem physical01 : Ready ⟨[1, 7, 11], some 12⟩ ∧ stepWord ⟨[1, 7, 11], some 12⟩ = ⟨[2, 15, 3], some 6⟩ := by
  decide +kernel

private theorem physical02 : Ready ⟨[1, 7, 3], some 14⟩ ∧ stepWord ⟨[1, 7, 3], some 14⟩ = ⟨[2, 14, 7], some 8⟩ := by
  decide +kernel

private theorem physical03 : Ready ⟨[17], some 12⟩ ∧ stepWord ⟨[17], some 12⟩ = ⟨[8, 11], none⟩ := by
  exact Agent104.DFASafety.NativeSamples.Edges010.edge03_valid

private theorem physical04 : Ready ⟨[2, 15, 3], some 6⟩ ∧ stepWord ⟨[2, 15, 3], some 6⟩ = ⟨[5, 10, 7], some 12⟩ := by
  decide +kernel

private theorem physical05 : Ready ⟨[2, 15, 3], some 8⟩ ∧ stepWord ⟨[2, 15, 3], some 8⟩ = ⟨[5, 10, 7], some 16⟩ := by
  decide +kernel

private theorem physical06 : Ready ⟨[2, 2, 6], some 14⟩ ∧ stepWord ⟨[2, 2, 6], some 14⟩ = ⟨[4, 4, 13], some 8⟩ := by
  decide +kernel

private theorem physical07 : Ready ⟨[4, 4], some 16⟩ ∧ stepWord ⟨[4, 4], some 16⟩ = ⟨[8, 9], some 12⟩ := by
  exact Agent104.DFASafety.NativeSamples.Edges022.edge19_valid

private theorem physical08 : Ready ⟨[4, 5], some 10⟩ ∧ stepWord ⟨[4, 5], some 10⟩ = ⟨[8, 11], some 0⟩ := by
  exact Agent104.DFASafety.NativeSamples.Edges023.edge00_valid

private theorem physical09 : Ready ⟨[6, 3], some 14⟩ ∧ stepWord ⟨[6, 3], some 14⟩ = ⟨[12, 7], some 8⟩ := by
  exact Agent104.DFASafety.NativeSamples.Edges029.edge07_valid

private theorem physical10 : Ready ⟨[8, 11], some 0⟩ ∧ stepWord ⟨[8, 11], some 0⟩ = ⟨[17, 2], some 2⟩ := by
  exact Agent104.DFASafety.NativeSamples.Edges033.edge15_valid

private theorem physical11 : Ready ⟨[8], some 16⟩ ∧ stepWord ⟨[8], some 16⟩ = ⟨[17], some 12⟩ := by
  exact Agent104.DFASafety.NativeSamples.Edges034.edge22_valid

theorem selected_physical_edges_valid :
    ∀ e ∈ selectedPhysicalEdges, Ready e.1 ∧ stepWord e.1 = e.2 := by
  intro e he
  change e ∈ [(⟨[1, 2, 6], some 18⟩, ⟨[2, 4, 13], some 16⟩), (⟨[1, 7, 11], some 12⟩, ⟨[2, 15, 3], some 6⟩), (⟨[1, 7, 3], some 14⟩, ⟨[2, 14, 7], some 8⟩), (⟨[17], some 12⟩, ⟨[8, 11], none⟩), (⟨[2, 15, 3], some 6⟩, ⟨[5, 10, 7], some 12⟩), (⟨[2, 15, 3], some 8⟩, ⟨[5, 10, 7], some 16⟩), (⟨[2, 2, 6], some 14⟩, ⟨[4, 4, 13], some 8⟩), (⟨[4, 4], some 16⟩, ⟨[8, 9], some 12⟩), (⟨[4, 5], some 10⟩, ⟨[8, 11], some 0⟩), (⟨[6, 3], some 14⟩, ⟨[12, 7], some 8⟩), (⟨[8, 11], some 0⟩, ⟨[17, 2], some 2⟩), (⟨[8], some 16⟩, ⟨[17], some 12⟩)] at he
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact physical00
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact physical01
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact physical02
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact physical03
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact physical04
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact physical05
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact physical06
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact physical07
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact physical08
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact physical09
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact physical10
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact physical11
  cases he

theorem selected_physical_edges_respected {N : Nat} (M : DFA N) (hc : Closed M) :
    ∀ e ∈ selectedPhysicalEdges, M.accepts e.1 → M.accepts e.2 := by
  intro e he
  exact NativeSamples.physical_edge_respected M hc e (selected_physical_edges_valid e he)

#print axioms selected_positive_words_mem
#print axioms selected_positive_words_accepted
#print axioms selected_physical_edges_valid
#print axioms selected_physical_edges_respected
end Agent104.DFASafety.Native22CoreFacts
