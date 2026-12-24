import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core
import P196.Automata.Actual196.FoldedDFA.NativeSamples.Negatives.Negative006
import P196.Automata.Actual196.FoldedDFA.NativeSamples.Negatives.Negative007
import P196.Automata.Actual196.FoldedDFA.NativeSamples.Negatives.Negative017
import P196.Automata.Actual196.FoldedDFA.NativeSamples.Negatives.Negative018
import P196.Automata.Actual196.FoldedDFA.NativeSamples.Negatives.Negative030
import P196.Automata.Actual196.FoldedDFA.NativeSamples.Negatives.Negative056
import P196.Automata.Actual196.FoldedDFA.NativeSamples.Negatives.Negative057

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Edges031
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved implication index 744. -/
def edge00 : Word × Word := (⟨[7, 12], some 0⟩, ⟨[15, 4], some 2⟩)

theorem edge00_valid : Ready edge00.1 ∧ stepWord edge00.1 = edge00.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative056.row01.initial Agent104.DFASafety.NativeSamples.Negative056.row01.tail
    Agent104.DFASafety.NativeSamples.Negative056.row01_checked edge00 (by decide +kernel)

/-- Saved implication index 745. -/
def edge01 : Word × Word := (⟨[7, 12], some 2⟩, ⟨[15, 4], some 6⟩)

theorem edge01_valid : Ready edge01.1 ∧ stepWord edge01.1 = edge01.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative056.row02.initial Agent104.DFASafety.NativeSamples.Negative056.row02.tail
    Agent104.DFASafety.NativeSamples.Negative056.row02_checked edge01 (by decide +kernel)

/-- Saved implication index 746. -/
def edge02 : Word × Word := (⟨[7, 12], some 6⟩, ⟨[15, 4], some 14⟩)

theorem edge02_valid : Ready edge02.1 ∧ stepWord edge02.1 = edge02.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative006.row02.initial Agent104.DFASafety.NativeSamples.Negative006.row02.tail
    Agent104.DFASafety.NativeSamples.Negative006.row02_checked edge02 (by decide +kernel)

/-- Saved implication index 747. -/
def edge03 : Word × Word := (⟨[7, 12], some 14⟩, ⟨[15, 5], some 10⟩)

theorem edge03_valid : Ready edge03.1 ∧ stepWord edge03.1 = edge03.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative006.row03.initial Agent104.DFASafety.NativeSamples.Negative006.row03.tail
    Agent104.DFASafety.NativeSamples.Negative006.row03_checked edge03 (by decide +kernel)

/-- Saved implication index 748. -/
def edge04 : Word × Word := (⟨[7, 12], none⟩, ⟨[15, 5], none⟩)

theorem edge04_valid : Ready edge04.1 ∧ stepWord edge04.1 = edge04.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative017.row23.initial Agent104.DFASafety.NativeSamples.Negative017.row23.tail
    Agent104.DFASafety.NativeSamples.Negative017.row23_checked edge04 (by decide +kernel)

/-- Saved implication index 749. -/
def edge05 : Word × Word := (⟨[7, 13], none⟩, ⟨[15, 7], none⟩)

theorem edge05_valid : Ready edge05.1 ∧ stepWord edge05.1 = edge05.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative017.row19.initial Agent104.DFASafety.NativeSamples.Negative017.row19.tail
    Agent104.DFASafety.NativeSamples.Negative017.row19_checked edge05 (by decide +kernel)

/-- Saved implication index 750. -/
def edge06 : Word × Word := (⟨[7, 14], some 0⟩, ⟨[15, 8], some 2⟩)

theorem edge06_valid : Ready edge06.1 ∧ stepWord edge06.1 = edge06.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative056.row07.initial Agent104.DFASafety.NativeSamples.Negative056.row07.tail
    Agent104.DFASafety.NativeSamples.Negative056.row07_checked edge06 (by decide +kernel)

/-- Saved implication index 751. -/
def edge07 : Word × Word := (⟨[7, 14], some 2⟩, ⟨[15, 8], some 6⟩)

theorem edge07_valid : Ready edge07.1 ∧ stepWord edge07.1 = edge07.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative030.row03.initial Agent104.DFASafety.NativeSamples.Negative030.row03.tail
    Agent104.DFASafety.NativeSamples.Negative030.row03_checked edge07 (by decide +kernel)

/-- Saved implication index 752. -/
def edge08 : Word × Word := (⟨[7, 14], some 6⟩, ⟨[15, 8], some 14⟩)

theorem edge08_valid : Ready edge08.1 ∧ stepWord edge08.1 = edge08.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative006.row07.initial Agent104.DFASafety.NativeSamples.Negative006.row07.tail
    Agent104.DFASafety.NativeSamples.Negative006.row07_checked edge08 (by decide +kernel)

/-- Saved implication index 753. -/
def edge09 : Word × Word := (⟨[7, 14], some 18⟩, ⟨[15, 9], some 18⟩)

theorem edge09_valid : Ready edge09.1 ∧ stepWord edge09.1 = edge09.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative030.row04.initial Agent104.DFASafety.NativeSamples.Negative030.row04.tail
    Agent104.DFASafety.NativeSamples.Negative030.row04_checked edge09 (by decide +kernel)

/-- Saved implication index 754. -/
def edge10 : Word × Word := (⟨[7, 14], none⟩, ⟨[15, 9], none⟩)

theorem edge10_valid : Ready edge10.1 ∧ stepWord edge10.1 = edge10.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative018.row00.initial Agent104.DFASafety.NativeSamples.Negative018.row00.tail
    Agent104.DFASafety.NativeSamples.Negative018.row00_checked edge10 (by decide +kernel)

/-- Saved implication index 755. -/
def edge11 : Word × Word := (⟨[7, 15], some 0⟩, ⟨[15, 10], some 2⟩)

theorem edge11_valid : Ready edge11.1 ∧ stepWord edge11.1 = edge11.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative056.row13.initial Agent104.DFASafety.NativeSamples.Negative056.row13.tail
    Agent104.DFASafety.NativeSamples.Negative056.row13_checked edge11 (by decide +kernel)

/-- Saved implication index 756. -/
def edge12 : Word × Word := (⟨[7, 15], some 8⟩, ⟨[15, 10], some 18⟩)

theorem edge12_valid : Ready edge12.1 ∧ stepWord edge12.1 = edge12.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative056.row14.initial Agent104.DFASafety.NativeSamples.Negative056.row14.tail
    Agent104.DFASafety.NativeSamples.Negative056.row14_checked edge12 (by decide +kernel)

/-- Saved implication index 757. -/
def edge13 : Word × Word := (⟨[7, 15], none⟩, ⟨[15, 11], none⟩)

theorem edge13_valid : Ready edge13.1 ∧ stepWord edge13.1 = edge13.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative007.row01.initial Agent104.DFASafety.NativeSamples.Negative007.row01.tail
    Agent104.DFASafety.NativeSamples.Negative007.row01_checked edge13 (by decide +kernel)

/-- Saved implication index 758. -/
def edge14 : Word × Word := (⟨[7, 16], some 0⟩, ⟨[15, 12], some 2⟩)

theorem edge14_valid : Ready edge14.1 ∧ stepWord edge14.1 = edge14.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative056.row16.initial Agent104.DFASafety.NativeSamples.Negative056.row16.tail
    Agent104.DFASafety.NativeSamples.Negative056.row16_checked edge14 (by decide +kernel)

/-- Saved implication index 759. -/
def edge15 : Word × Word := (⟨[7, 16], some 14⟩, ⟨[15, 13], some 10⟩)

theorem edge15_valid : Ready edge15.1 ∧ stepWord edge15.1 = edge15.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative030.row07.initial Agent104.DFASafety.NativeSamples.Negative030.row07.tail
    Agent104.DFASafety.NativeSamples.Negative030.row07_checked edge15 (by decide +kernel)

/-- Saved implication index 760. -/
def edge16 : Word × Word := (⟨[7, 16], some 18⟩, ⟨[15, 13], some 18⟩)

theorem edge16_valid : Ready edge16.1 ∧ stepWord edge16.1 = edge16.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative030.row08.initial Agent104.DFASafety.NativeSamples.Negative030.row08.tail
    Agent104.DFASafety.NativeSamples.Negative030.row08_checked edge16 (by decide +kernel)

/-- Saved implication index 761. -/
def edge17 : Word × Word := (⟨[7, 17], some 0⟩, ⟨[15, 14], some 2⟩)

theorem edge17_valid : Ready edge17.1 ∧ stepWord edge17.1 = edge17.2 := by
  decide +kernel

/-- Saved implication index 762. -/
def edge18 : Word × Word := (⟨[7, 17], some 2⟩, ⟨[15, 14], some 6⟩)

theorem edge18_valid : Ready edge18.1 ∧ stepWord edge18.1 = edge18.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative030.row09.initial Agent104.DFASafety.NativeSamples.Negative030.row09.tail
    Agent104.DFASafety.NativeSamples.Negative030.row09_checked edge18 (by decide +kernel)

/-- Saved implication index 763. -/
def edge19 : Word × Word := (⟨[7, 17], some 4⟩, ⟨[15, 14], some 10⟩)

theorem edge19_valid : Ready edge19.1 ∧ stepWord edge19.1 = edge19.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative057.row03.initial Agent104.DFASafety.NativeSamples.Negative057.row03.tail
    Agent104.DFASafety.NativeSamples.Negative057.row03_checked edge19 (by decide +kernel)

/-- Saved implication index 764. -/
def edge20 : Word × Word := (⟨[7, 17], some 6⟩, ⟨[15, 14], some 14⟩)

theorem edge20_valid : Ready edge20.1 ∧ stepWord edge20.1 = edge20.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative057.row04.initial Agent104.DFASafety.NativeSamples.Negative057.row04.tail
    Agent104.DFASafety.NativeSamples.Negative057.row04_checked edge20 (by decide +kernel)

/-- Saved implication index 765. -/
def edge21 : Word × Word := (⟨[7, 17], some 8⟩, ⟨[15, 14], some 18⟩)

theorem edge21_valid : Ready edge21.1 ∧ stepWord edge21.1 = edge21.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative057.row05.initial Agent104.DFASafety.NativeSamples.Negative057.row05.tail
    Agent104.DFASafety.NativeSamples.Negative057.row05_checked edge21 (by decide +kernel)

/-- Saved implication index 766. -/
def edge22 : Word × Word := (⟨[7, 17], some 10⟩, ⟨[15, 15], some 2⟩)

theorem edge22_valid : Ready edge22.1 ∧ stepWord edge22.1 = edge22.2 := by
  decide +kernel

/-- Saved implication index 767. -/
def edge23 : Word × Word := (⟨[7, 17], some 16⟩, ⟨[15, 15], some 14⟩)

theorem edge23_valid : Ready edge23.1 ∧ stepWord edge23.1 = edge23.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative057.row06.initial Agent104.DFASafety.NativeSamples.Negative057.row06.tail
    Agent104.DFASafety.NativeSamples.Negative057.row06_checked edge23 (by decide +kernel)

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
end Agent104.DFASafety.NativeSamples.Edges031
