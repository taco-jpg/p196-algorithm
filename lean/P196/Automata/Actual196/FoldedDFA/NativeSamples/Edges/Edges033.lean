import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core
import P196.Automata.Actual196.FoldedDFA.NativeSamples.Negatives.Negative004
import P196.Automata.Actual196.FoldedDFA.NativeSamples.Negatives.Negative005
import P196.Automata.Actual196.FoldedDFA.NativeSamples.Negatives.Negative013
import P196.Automata.Actual196.FoldedDFA.NativeSamples.Negatives.Negative019
import P196.Automata.Actual196.FoldedDFA.NativeSamples.Negatives.Negative024
import P196.Automata.Actual196.FoldedDFA.NativeSamples.Negatives.Negative060
import P196.Automata.Actual196.FoldedDFA.NativeSamples.Negatives.Negative061
import P196.Automata.Actual196.FoldedDFA.NativeSamples.Negatives.Negative062
import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.Checks

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Edges033
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved implication index 792. -/
def edge00 : Word × Word := (⟨[7, 9], some 16⟩, ⟨[15, 9], some 12⟩)

theorem edge00_valid : Ready edge00.1 ∧ stepWord edge00.1 = edge00.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative004.row11.initial Agent104.DFASafety.NativeSamples.Negative004.row11.tail
    Agent104.DFASafety.NativeSamples.Negative004.row11_checked edge00 (by decide +kernel)

/-- Saved implication index 793. -/
def edge01 : Word × Word := (⟨[7, 9], some 18⟩, ⟨[15, 9], some 16⟩)

theorem edge01_valid : Ready edge01.1 ∧ stepWord edge01.1 = edge01.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative005.row11.initial Agent104.DFASafety.NativeSamples.Negative005.row11.tail
    Agent104.DFASafety.NativeSamples.Negative005.row11_checked edge01 (by decide +kernel)

/-- Saved implication index 794. -/
def edge02 : Word × Word := (⟨[7], some 0⟩, ⟨[14], some 0⟩)

theorem edge02_valid : Ready edge02.1 ∧ stepWord edge02.1 = edge02.2 := by
  decide +kernel

/-- Saved implication index 795. -/
def edge03 : Word × Word := (⟨[7], some 2⟩, ⟨[14], some 4⟩)

theorem edge03_valid : Ready edge03.1 ∧ stepWord edge03.1 = edge03.2 := by
  decide +kernel

/-- Saved implication index 796. -/
def edge04 : Word × Word := (⟨[7], some 4⟩, ⟨[14], some 8⟩)

theorem edge04_valid : Ready edge04.1 ∧ stepWord edge04.1 = edge04.2 := by
  decide +kernel

/-- Saved implication index 797. -/
def edge05 : Word × Word := (⟨[7], some 6⟩, ⟨[14], some 12⟩)

theorem edge05_valid : Ready edge05.1 ∧ stepWord edge05.1 = edge05.2 := by
  decide +kernel

/-- Saved implication index 798. -/
def edge06 : Word × Word := (⟨[7], some 8⟩, ⟨[14], some 16⟩)

theorem edge06_valid : Ready edge06.1 ∧ stepWord edge06.1 = edge06.2 := by
  decide +kernel

/-- Saved implication index 799. -/
def edge07 : Word × Word := (⟨[7], some 10⟩, ⟨[15], some 0⟩)

theorem edge07_valid : Ready edge07.1 ∧ stepWord edge07.1 = edge07.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative060.row18.initial Agent104.DFASafety.NativeSamples.Negative060.row18.tail
    Agent104.DFASafety.NativeSamples.Negative060.row18_checked edge07 (by decide +kernel)

/-- Saved implication index 800. -/
def edge08 : Word × Word := (⟨[7], some 12⟩, ⟨[15], some 4⟩)

theorem edge08_valid : Ready edge08.1 ∧ stepWord edge08.1 = edge08.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative013.row05.initial Agent104.DFASafety.NativeSamples.Negative013.row05.tail
    Agent104.DFASafety.NativeSamples.Negative013.row05_checked edge08 (by decide +kernel)

/-- Saved implication index 801. -/
def edge09 : Word × Word := (⟨[7], some 14⟩, ⟨[15], some 8⟩)

theorem edge09_valid : Ready edge09.1 ∧ stepWord edge09.1 = edge09.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative060.row20.initial Agent104.DFASafety.NativeSamples.Negative060.row20.tail
    Agent104.DFASafety.NativeSamples.Negative060.row20_checked edge09 (by decide +kernel)

/-- Saved implication index 802. -/
def edge10 : Word × Word := (⟨[7], some 16⟩, ⟨[15], some 12⟩)

theorem edge10_valid : Ready edge10.1 ∧ stepWord edge10.1 = edge10.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative060.row21.initial Agent104.DFASafety.NativeSamples.Negative060.row21.tail
    Agent104.DFASafety.NativeSamples.Negative060.row21_checked edge10 (by decide +kernel)

/-- Saved implication index 803. -/
def edge11 : Word × Word := (⟨[7], some 18⟩, ⟨[15], some 16⟩)

theorem edge11_valid : Ready edge11.1 ∧ stepWord edge11.1 = edge11.2 := by
  exact forwardChain_edge TwentyStateLowerBound.certificate.positiveSeed
    TwentyStateLowerBound.certificate.positiveTail
    TwentyStateLowerBound.positive_transitions_checked edge11 (by decide +kernel)

/-- Saved implication index 804. -/
def edge12 : Word × Word := (⟨[8, 1], some 10⟩, ⟨[16, 3], some 0⟩)

theorem edge12_valid : Ready edge12.1 ∧ stepWord edge12.1 = edge12.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative061.row01.initial Agent104.DFASafety.NativeSamples.Negative061.row01.tail
    Agent104.DFASafety.NativeSamples.Negative061.row01_checked edge12 (by decide +kernel)

/-- Saved implication index 805. -/
def edge13 : Word × Word := (⟨[8, 10], some 2⟩, ⟨[17, 0], some 6⟩)

theorem edge13_valid : Ready edge13.1 ∧ stepWord edge13.1 = edge13.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative061.row03.initial Agent104.DFASafety.NativeSamples.Negative061.row03.tail
    Agent104.DFASafety.NativeSamples.Negative061.row03_checked edge13 (by decide +kernel)

/-- Saved implication index 806. -/
def edge14 : Word × Word := (⟨[8, 10], some 10⟩, ⟨[17, 1], some 2⟩)

theorem edge14_valid : Ready edge14.1 ∧ stepWord edge14.1 = edge14.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative061.row04.initial Agent104.DFASafety.NativeSamples.Negative061.row04.tail
    Agent104.DFASafety.NativeSamples.Negative061.row04_checked edge14 (by decide +kernel)

/-- Saved implication index 807. -/
def edge15 : Word × Word := (⟨[8, 11], some 0⟩, ⟨[17, 2], some 2⟩)

theorem edge15_valid : Ready edge15.1 ∧ stepWord edge15.1 = edge15.2 := by
  decide +kernel

/-- Saved implication index 808. -/
def edge16 : Word × Word := (⟨[8, 11], some 6⟩, ⟨[17, 2], some 14⟩)

theorem edge16_valid : Ready edge16.1 ∧ stepWord edge16.1 = edge16.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative019.row00.initial Agent104.DFASafety.NativeSamples.Negative019.row00.tail
    Agent104.DFASafety.NativeSamples.Negative019.row00_checked edge16 (by decide +kernel)

/-- Saved implication index 809. -/
def edge17 : Word × Word := (⟨[8, 11], some 12⟩, ⟨[17, 3], some 6⟩)

theorem edge17_valid : Ready edge17.1 ∧ stepWord edge17.1 = edge17.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative024.row00.initial Agent104.DFASafety.NativeSamples.Negative024.row00.tail
    Agent104.DFASafety.NativeSamples.Negative024.row00_checked edge17 (by decide +kernel)

/-- Saved implication index 810. -/
def edge18 : Word × Word := (⟨[8, 11], some 14⟩, ⟨[17, 3], some 10⟩)

theorem edge18_valid : Ready edge18.1 ∧ stepWord edge18.1 = edge18.2 := by
  decide +kernel

/-- Saved implication index 811. -/
def edge19 : Word × Word := (⟨[8, 11], none⟩, ⟨[17, 3], none⟩)

theorem edge19_valid : Ready edge19.1 ∧ stepWord edge19.1 = edge19.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative019.row00.initial Agent104.DFASafety.NativeSamples.Negative019.row00.tail
    Agent104.DFASafety.NativeSamples.Negative019.row00_checked edge19 (by decide +kernel)

/-- Saved implication index 812. -/
def edge20 : Word × Word := (⟨[8, 12], some 0⟩, ⟨[17, 4], some 2⟩)

theorem edge20_valid : Ready edge20.1 ∧ stepWord edge20.1 = edge20.2 := by
  decide +kernel

/-- Saved implication index 813. -/
def edge21 : Word × Word := (⟨[8, 12], some 6⟩, ⟨[17, 4], some 14⟩)

theorem edge21_valid : Ready edge21.1 ∧ stepWord edge21.1 = edge21.2 := by
  decide +kernel

/-- Saved implication index 814. -/
def edge22 : Word × Word := (⟨[8, 12], some 12⟩, ⟨[17, 5], some 6⟩)

theorem edge22_valid : Ready edge22.1 ∧ stepWord edge22.1 = edge22.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative062.row00.initial Agent104.DFASafety.NativeSamples.Negative062.row00.tail
    Agent104.DFASafety.NativeSamples.Negative062.row00_checked edge22 (by decide +kernel)

/-- Saved implication index 815. -/
def edge23 : Word × Word := (⟨[8, 12], some 14⟩, ⟨[17, 5], some 10⟩)

theorem edge23_valid : Ready edge23.1 ∧ stepWord edge23.1 = edge23.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative062.row01.initial Agent104.DFASafety.NativeSamples.Negative062.row01.tail
    Agent104.DFASafety.NativeSamples.Negative062.row01_checked edge23 (by decide +kernel)

def edges : List (Word × Word) := [edge00, edge01, edge02, edge03, edge04, edge05, edge06, edge07, edge08, edge09, edge10, edge11, edge12, edge13, edge14, edge15, edge16, edge17, edge18, edge19, edge20, edge21, edge22, edge23]

theorem edges_valid : ∀ e ∈ edges, Ready e.1 ∧ stepWord e.1 = e.2 := by
  intro r hr
  change r ∈ [edge00, edge01, edge02, edge03, edge04, edge05, edge06, edge07, edge08, edge09, edge10, edge11, edge12, edge13, edge14, edge15, edge16, edge17, edge18, edge19, edge20, edge21, edge22, edge23] at hr
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact edge00_valid
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact edge01_valid
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact edge02_valid
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact edge03_valid
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact edge04_valid
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact edge05_valid
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact edge06_valid
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact edge07_valid
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact edge08_valid
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact edge09_valid
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact edge10_valid
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact edge11_valid
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact edge12_valid
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact edge13_valid
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact edge14_valid
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact edge15_valid
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact edge16_valid
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact edge17_valid
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact edge18_valid
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact edge19_valid
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact edge20_valid
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact edge21_valid
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact edge22_valid
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact edge23_valid
  cases hr

theorem edges_respected {N : Nat} (M : DFA N) (hc : Closed M) :
    ∀ e ∈ edges, M.accepts e.1 → M.accepts e.2 := by
  intro e he
  exact physical_edge_respected M hc e (edges_valid e he)

#print axioms edges_valid
#print axioms edges_respected
end Agent104.DFASafety.NativeSamples.Edges033
