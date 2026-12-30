import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core
import P196.Automata.Actual196.FoldedDFA.NativeSamples.Negatives.Negative009
import P196.Automata.Actual196.FoldedDFA.NativeSamples.Negatives.Negative011
import P196.Automata.Actual196.FoldedDFA.NativeSamples.Negatives.Negative016
import P196.Automata.Actual196.FoldedDFA.NativeSamples.Negatives.Negative022
import P196.Automata.Actual196.FoldedDFA.NativeSamples.Negatives.Negative023
import P196.Automata.Actual196.FoldedDFA.NativeSamples.Negatives.Negative044
import P196.Automata.Actual196.FoldedDFA.NativeSamples.Negatives.Negative045

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Edges025
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved implication index 600. -/
def edge00 : Word × Word := (⟨[5, 11], some 10⟩, ⟨[11, 3], some 2⟩)

theorem edge00_valid : Ready edge00.1 ∧ stepWord edge00.1 = edge00.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative022.row16.initial Agent104.DFASafety.NativeSamples.Negative022.row16.tail
    Agent104.DFASafety.NativeSamples.Negative022.row16_checked edge00 (by decide +kernel)

/-- Saved implication index 601. -/
def edge01 : Word × Word := (⟨[5, 11], some 14⟩, ⟨[11, 3], some 10⟩)

theorem edge01_valid : Ready edge01.1 ∧ stepWord edge01.1 = edge01.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative044.row21.initial Agent104.DFASafety.NativeSamples.Negative044.row21.tail
    Agent104.DFASafety.NativeSamples.Negative044.row21_checked edge01 (by decide +kernel)

/-- Saved implication index 602. -/
def edge02 : Word × Word := (⟨[5, 11], none⟩, ⟨[11, 3], none⟩)

theorem edge02_valid : Ready edge02.1 ∧ stepWord edge02.1 = edge02.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative022.row19.initial Agent104.DFASafety.NativeSamples.Negative022.row19.tail
    Agent104.DFASafety.NativeSamples.Negative022.row19_checked edge02 (by decide +kernel)

/-- Saved implication index 603. -/
def edge03 : Word × Word := (⟨[5, 12], some 0⟩, ⟨[11, 4], some 2⟩)

theorem edge03_valid : Ready edge03.1 ∧ stepWord edge03.1 = edge03.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative045.row00.initial Agent104.DFASafety.NativeSamples.Negative045.row00.tail
    Agent104.DFASafety.NativeSamples.Negative045.row00_checked edge03 (by decide +kernel)

/-- Saved implication index 604. -/
def edge04 : Word × Word := (⟨[5, 12], some 2⟩, ⟨[11, 4], some 6⟩)

theorem edge04_valid : Ready edge04.1 ∧ stepWord edge04.1 = edge04.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative023.row07.initial Agent104.DFASafety.NativeSamples.Negative023.row07.tail
    Agent104.DFASafety.NativeSamples.Negative023.row07_checked edge04 (by decide +kernel)

/-- Saved implication index 605. -/
def edge05 : Word × Word := (⟨[5, 12], some 6⟩, ⟨[11, 4], some 14⟩)

theorem edge05_valid : Ready edge05.1 ∧ stepWord edge05.1 = edge05.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative023.row08.initial Agent104.DFASafety.NativeSamples.Negative023.row08.tail
    Agent104.DFASafety.NativeSamples.Negative023.row08_checked edge05 (by decide +kernel)

/-- Saved implication index 606. -/
def edge06 : Word × Word := (⟨[5, 12], none⟩, ⟨[11, 5], none⟩)

theorem edge06_valid : Ready edge06.1 ∧ stepWord edge06.1 = edge06.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative016.row19.initial Agent104.DFASafety.NativeSamples.Negative016.row19.tail
    Agent104.DFASafety.NativeSamples.Negative016.row19_checked edge06 (by decide +kernel)

/-- Saved implication index 607. -/
def edge07 : Word × Word := (⟨[5, 13], none⟩, ⟨[11, 7], none⟩)

theorem edge07_valid : Ready edge07.1 ∧ stepWord edge07.1 = edge07.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative045.row04.initial Agent104.DFASafety.NativeSamples.Negative045.row04.tail
    Agent104.DFASafety.NativeSamples.Negative045.row04_checked edge07 (by decide +kernel)

/-- Saved implication index 608. -/
def edge08 : Word × Word := (⟨[5, 14], some 2⟩, ⟨[11, 8], some 6⟩)

theorem edge08_valid : Ready edge08.1 ∧ stepWord edge08.1 = edge08.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative011.row21.initial Agent104.DFASafety.NativeSamples.Negative011.row21.tail
    Agent104.DFASafety.NativeSamples.Negative011.row21_checked edge08 (by decide +kernel)

/-- Saved implication index 609. -/
def edge09 : Word × Word := (⟨[5, 14], some 6⟩, ⟨[11, 8], some 14⟩)

theorem edge09_valid : Ready edge09.1 ∧ stepWord edge09.1 = edge09.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative023.row13.initial Agent104.DFASafety.NativeSamples.Negative023.row13.tail
    Agent104.DFASafety.NativeSamples.Negative023.row13_checked edge09 (by decide +kernel)

/-- Saved implication index 610. -/
def edge10 : Word × Word := (⟨[5, 14], some 16⟩, ⟨[11, 9], some 14⟩)

theorem edge10_valid : Ready edge10.1 ∧ stepWord edge10.1 = edge10.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative045.row08.initial Agent104.DFASafety.NativeSamples.Negative045.row08.tail
    Agent104.DFASafety.NativeSamples.Negative045.row08_checked edge10 (by decide +kernel)

/-- Saved implication index 611. -/
def edge11 : Word × Word := (⟨[5, 14], none⟩, ⟨[11, 9], none⟩)

theorem edge11_valid : Ready edge11.1 ∧ stepWord edge11.1 = edge11.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative016.row20.initial Agent104.DFASafety.NativeSamples.Negative016.row20.tail
    Agent104.DFASafety.NativeSamples.Negative016.row20_checked edge11 (by decide +kernel)

/-- Saved implication index 612. -/
def edge12 : Word × Word := (⟨[5, 15], some 0⟩, ⟨[11, 10], some 2⟩)

theorem edge12_valid : Ready edge12.1 ∧ stepWord edge12.1 = edge12.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative045.row10.initial Agent104.DFASafety.NativeSamples.Negative045.row10.tail
    Agent104.DFASafety.NativeSamples.Negative045.row10_checked edge12 (by decide +kernel)

/-- Saved implication index 613. -/
def edge13 : Word × Word := (⟨[5, 15], some 16⟩, ⟨[11, 11], some 14⟩)

theorem edge13_valid : Ready edge13.1 ∧ stepWord edge13.1 = edge13.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative045.row11.initial Agent104.DFASafety.NativeSamples.Negative045.row11.tail
    Agent104.DFASafety.NativeSamples.Negative045.row11_checked edge13 (by decide +kernel)

/-- Saved implication index 614. -/
def edge14 : Word × Word := (⟨[5, 16], some 16⟩, ⟨[11, 13], some 14⟩)

theorem edge14_valid : Ready edge14.1 ∧ stepWord edge14.1 = edge14.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative045.row12.initial Agent104.DFASafety.NativeSamples.Negative045.row12.tail
    Agent104.DFASafety.NativeSamples.Negative045.row12_checked edge14 (by decide +kernel)

/-- Saved implication index 615. -/
def edge15 : Word × Word := (⟨[5, 16], none⟩, ⟨[11, 13], none⟩)

theorem edge15_valid : Ready edge15.1 ∧ stepWord edge15.1 = edge15.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative045.row13.initial Agent104.DFASafety.NativeSamples.Negative045.row13.tail
    Agent104.DFASafety.NativeSamples.Negative045.row13_checked edge15 (by decide +kernel)

/-- Saved implication index 616. -/
def edge16 : Word × Word := (⟨[5, 17], some 2⟩, ⟨[11, 14], some 6⟩)

theorem edge16_valid : Ready edge16.1 ∧ stepWord edge16.1 = edge16.2 := by
  decide +kernel

/-- Saved implication index 617. -/
def edge17 : Word × Word := (⟨[5, 17], some 6⟩, ⟨[11, 14], some 14⟩)

theorem edge17_valid : Ready edge17.1 ∧ stepWord edge17.1 = edge17.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative045.row14.initial Agent104.DFASafety.NativeSamples.Negative045.row14.tail
    Agent104.DFASafety.NativeSamples.Negative045.row14_checked edge17 (by decide +kernel)

/-- Saved implication index 618. -/
def edge18 : Word × Word := (⟨[5, 17], some 10⟩, ⟨[11, 15], some 2⟩)

theorem edge18_valid : Ready edge18.1 ∧ stepWord edge18.1 = edge18.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative045.row15.initial Agent104.DFASafety.NativeSamples.Negative045.row15.tail
    Agent104.DFASafety.NativeSamples.Negative045.row15_checked edge18 (by decide +kernel)

/-- Saved implication index 619. -/
def edge19 : Word × Word := (⟨[5, 18], some 10⟩, ⟨[11, 17], some 2⟩)

theorem edge19_valid : Ready edge19.1 ∧ stepWord edge19.1 = edge19.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative045.row16.initial Agent104.DFASafety.NativeSamples.Negative045.row16.tail
    Agent104.DFASafety.NativeSamples.Negative045.row16_checked edge19 (by decide +kernel)

/-- Saved implication index 620. -/
def edge20 : Word × Word := (⟨[5, 18], some 14⟩, ⟨[11, 17], some 10⟩)

theorem edge20_valid : Ready edge20.1 ∧ stepWord edge20.1 = edge20.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative045.row17.initial Agent104.DFASafety.NativeSamples.Negative045.row17.tail
    Agent104.DFASafety.NativeSamples.Negative045.row17_checked edge20 (by decide +kernel)

/-- Saved implication index 621. -/
def edge21 : Word × Word := (⟨[5, 2], some 10⟩, ⟨[10, 5], some 0⟩)

theorem edge21_valid : Ready edge21.1 ∧ stepWord edge21.1 = edge21.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative045.row20.initial Agent104.DFASafety.NativeSamples.Negative045.row20.tail
    Agent104.DFASafety.NativeSamples.Negative045.row20_checked edge21 (by decide +kernel)

/-- Saved implication index 622. -/
def edge22 : Word × Word := (⟨[5, 2], some 16⟩, ⟨[10, 5], some 12⟩)

theorem edge22_valid : Ready edge22.1 ∧ stepWord edge22.1 = edge22.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative045.row21.initial Agent104.DFASafety.NativeSamples.Negative045.row21.tail
    Agent104.DFASafety.NativeSamples.Negative045.row21_checked edge22 (by decide +kernel)

/-- Saved implication index 623. -/
def edge23 : Word × Word := (⟨[5, 2], some 18⟩, ⟨[10, 5], some 16⟩)

theorem edge23_valid : Ready edge23.1 ∧ stepWord edge23.1 = edge23.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative009.row16.initial Agent104.DFASafety.NativeSamples.Negative009.row16.tail
    Agent104.DFASafety.NativeSamples.Negative009.row16_checked edge23 (by decide +kernel)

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
end Agent104.DFASafety.NativeSamples.Edges025
