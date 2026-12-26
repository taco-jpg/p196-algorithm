import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core
import P196.Automata.Actual196.FoldedDFA.NativeSamples.Negatives.Negative020
import P196.Automata.Actual196.FoldedDFA.NativeSamples.Negatives.Negative025
import P196.Automata.Actual196.FoldedDFA.NativeSamples.Negatives.Negative043
import P196.Automata.Actual196.FoldedDFA.NativeSamples.Negatives.Negative067
import P196.Automata.Actual196.FoldedDFA.NativeSamples.Negatives.Negative068

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Edges036
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved implication index 864. -/
def edge00 : Word × Word := (⟨[9, 7], some 14⟩, ⟨[18, 15], some 8⟩)

theorem edge00_valid : Ready edge00.1 ∧ stepWord edge00.1 = edge00.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative025.row15.initial Agent104.DFASafety.NativeSamples.Negative025.row15.tail
    Agent104.DFASafety.NativeSamples.Negative025.row15_checked edge00 (by decide +kernel)

/-- Saved implication index 865. -/
def edge01 : Word × Word := (⟨[9, 8], some 10⟩, ⟨[18, 17], some 0⟩)

theorem edge01_valid : Ready edge01.1 ∧ stepWord edge01.1 = edge01.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative067.row16.initial Agent104.DFASafety.NativeSamples.Negative067.row16.tail
    Agent104.DFASafety.NativeSamples.Negative067.row16_checked edge01 (by decide +kernel)

/-- Saved implication index 866. -/
def edge02 : Word × Word := (⟨[9, 8], some 14⟩, ⟨[18, 17], some 8⟩)

theorem edge02_valid : Ready edge02.1 ∧ stepWord edge02.1 = edge02.2 := by
  decide +kernel

/-- Saved implication index 867. -/
def edge03 : Word × Word := (⟨[9], some 0⟩, ⟨[18], some 0⟩)

theorem edge03_valid : Ready edge03.1 ∧ stepWord edge03.1 = edge03.2 := by
  decide +kernel

/-- Saved implication index 868. -/
def edge04 : Word × Word := (⟨[9], some 2⟩, ⟨[18], some 4⟩)

theorem edge04_valid : Ready edge04.1 ∧ stepWord edge04.1 = edge04.2 := by
  decide +kernel

/-- Saved implication index 869. -/
def edge05 : Word × Word := (⟨[9], some 4⟩, ⟨[18], some 8⟩)

theorem edge05_valid : Ready edge05.1 ∧ stepWord edge05.1 = edge05.2 := by
  decide +kernel

/-- Saved implication index 870. -/
def edge06 : Word × Word := (⟨[9], some 6⟩, ⟨[18], some 12⟩)

theorem edge06_valid : Ready edge06.1 ∧ stepWord edge06.1 = edge06.2 := by
  decide +kernel

/-- Saved implication index 871. -/
def edge07 : Word × Word := (⟨[9], some 8⟩, ⟨[18], some 16⟩)

theorem edge07_valid : Ready edge07.1 ∧ stepWord edge07.1 = edge07.2 := by
  decide +kernel

/-- Saved implication index 872. -/
def edge08 : Word × Word := (⟨[9], some 10⟩, ⟨[10, 0], none⟩)

theorem edge08_valid : Ready edge08.1 ∧ stepWord edge08.1 = edge08.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative068.row07.initial Agent104.DFASafety.NativeSamples.Negative068.row07.tail
    Agent104.DFASafety.NativeSamples.Negative068.row07_checked edge08 (by decide +kernel)

/-- Saved implication index 873. -/
def edge09 : Word × Word := (⟨[9], some 12⟩, ⟨[10, 2], none⟩)

theorem edge09_valid : Ready edge09.1 ∧ stepWord edge09.1 = edge09.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative043.row14.initial Agent104.DFASafety.NativeSamples.Negative043.row14.tail
    Agent104.DFASafety.NativeSamples.Negative043.row14_checked edge09 (by decide +kernel)

/-- Saved implication index 874. -/
def edge10 : Word × Word := (⟨[9], some 14⟩, ⟨[10, 4], none⟩)

theorem edge10_valid : Ready edge10.1 ∧ stepWord edge10.1 = edge10.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative068.row09.initial Agent104.DFASafety.NativeSamples.Negative068.row09.tail
    Agent104.DFASafety.NativeSamples.Negative068.row09_checked edge10 (by decide +kernel)

/-- Saved implication index 875. -/
def edge11 : Word × Word := (⟨[9], some 16⟩, ⟨[10, 6], none⟩)

theorem edge11_valid : Ready edge11.1 ∧ stepWord edge11.1 = edge11.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative043.row15.initial Agent104.DFASafety.NativeSamples.Negative043.row15.tail
    Agent104.DFASafety.NativeSamples.Negative043.row15_checked edge11 (by decide +kernel)

/-- Saved implication index 876. -/
def edge12 : Word × Word := (⟨[9], some 18⟩, ⟨[10, 8], none⟩)

theorem edge12_valid : Ready edge12.1 ∧ stepWord edge12.1 = edge12.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative020.row00.initial Agent104.DFASafety.NativeSamples.Negative020.row00.tail
    Agent104.DFASafety.NativeSamples.Negative020.row00_checked edge12 (by decide +kernel)

def edges : List (Word × Word) := [edge00, edge01, edge02, edge03, edge04, edge05, edge06, edge07, edge08, edge09, edge10, edge11, edge12]

theorem edges_valid : ∀ e ∈ edges, Ready e.1 ∧ stepWord e.1 = e.2 := by
  intro r hr
  change r ∈ [edge00, edge01, edge02, edge03, edge04, edge05, edge06, edge07, edge08, edge09, edge10, edge11, edge12] at hr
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
  cases hr

theorem edges_respected {N : Nat} (M : DFA N) (hc : Closed M) :
    ∀ e ∈ edges, M.accepts e.1 → M.accepts e.2 := by
  intro e he
  exact physical_edge_respected M hc e (edges_valid e he)

#print axioms edges_valid
#print axioms edges_respected
end Agent104.DFASafety.NativeSamples.Edges036
