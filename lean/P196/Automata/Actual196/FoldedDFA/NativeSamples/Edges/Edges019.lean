import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core
import P196.Automata.Actual196.FoldedDFA.NativeSamples.Negatives.Negative013
import P196.Automata.Actual196.FoldedDFA.NativeSamples.Negatives.Negative020
import P196.Automata.Actual196.FoldedDFA.NativeSamples.Negatives.Negative034
import P196.Automata.Actual196.FoldedDFA.NativeSamples.Negatives.Negative035

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Edges019
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved implication index 456. -/
def edge00 : Word × Word := (⟨[3], some 8⟩, ⟨[6], some 16⟩)

theorem edge00_valid : Ready edge00.1 ∧ stepWord edge00.1 = edge00.2 := by
  decide +kernel

/-- Saved implication index 457. -/
def edge01 : Word × Word := (⟨[3], some 10⟩, ⟨[7], some 0⟩)

theorem edge01_valid : Ready edge01.1 ∧ stepWord edge01.1 = edge01.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative034.row11.initial Agent104.DFASafety.NativeSamples.Negative034.row11.tail
    Agent104.DFASafety.NativeSamples.Negative034.row11_checked edge01 (by decide +kernel)

/-- Saved implication index 458. -/
def edge02 : Word × Word := (⟨[3], some 12⟩, ⟨[7], some 4⟩)

theorem edge02_valid : Ready edge02.1 ∧ stepWord edge02.1 = edge02.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative013.row04.initial Agent104.DFASafety.NativeSamples.Negative013.row04.tail
    Agent104.DFASafety.NativeSamples.Negative013.row04_checked edge02 (by decide +kernel)

/-- Saved implication index 459. -/
def edge03 : Word × Word := (⟨[3], some 14⟩, ⟨[7], some 8⟩)

theorem edge03_valid : Ready edge03.1 ∧ stepWord edge03.1 = edge03.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative034.row13.initial Agent104.DFASafety.NativeSamples.Negative034.row13.tail
    Agent104.DFASafety.NativeSamples.Negative034.row13_checked edge03 (by decide +kernel)

/-- Saved implication index 460. -/
def edge04 : Word × Word := (⟨[3], some 16⟩, ⟨[7], some 12⟩)

theorem edge04_valid : Ready edge04.1 ∧ stepWord edge04.1 = edge04.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative013.row05.initial Agent104.DFASafety.NativeSamples.Negative013.row05.tail
    Agent104.DFASafety.NativeSamples.Negative013.row05_checked edge04 (by decide +kernel)

/-- Saved implication index 461. -/
def edge05 : Word × Word := (⟨[3], some 18⟩, ⟨[7], some 16⟩)

theorem edge05_valid : Ready edge05.1 ∧ stepWord edge05.1 = edge05.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative034.row15.initial Agent104.DFASafety.NativeSamples.Negative034.row15.tail
    Agent104.DFASafety.NativeSamples.Negative034.row15_checked edge05 (by decide +kernel)

/-- Saved implication index 462. -/
def edge06 : Word × Word := (⟨[4, 0], some 10⟩, ⟨[8, 1], some 0⟩)

theorem edge06_valid : Ready edge06.1 ∧ stepWord edge06.1 = edge06.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative034.row21.initial Agent104.DFASafety.NativeSamples.Negative034.row21.tail
    Agent104.DFASafety.NativeSamples.Negative034.row21_checked edge06 (by decide +kernel)

/-- Saved implication index 463. -/
def edge07 : Word × Word := (⟨[4, 0], some 14⟩, ⟨[8, 1], some 8⟩)

theorem edge07_valid : Ready edge07.1 ∧ stepWord edge07.1 = edge07.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative034.row22.initial Agent104.DFASafety.NativeSamples.Negative034.row22.tail
    Agent104.DFASafety.NativeSamples.Negative034.row22_checked edge07 (by decide +kernel)

/-- Saved implication index 464. -/
def edge08 : Word × Word := (⟨[4, 0], some 16⟩, ⟨[8, 1], some 12⟩)

theorem edge08_valid : Ready edge08.1 ∧ stepWord edge08.1 = edge08.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative034.row23.initial Agent104.DFASafety.NativeSamples.Negative034.row23.tail
    Agent104.DFASafety.NativeSamples.Negative034.row23_checked edge08 (by decide +kernel)

/-- Saved implication index 465. -/
def edge09 : Word × Word := (⟨[4, 0], some 18⟩, ⟨[8, 1], some 16⟩)

theorem edge09_valid : Ready edge09.1 ∧ stepWord edge09.1 = edge09.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative035.row00.initial Agent104.DFASafety.NativeSamples.Negative035.row00.tail
    Agent104.DFASafety.NativeSamples.Negative035.row00_checked edge09 (by decide +kernel)

/-- Saved implication index 466. -/
def edge10 : Word × Word := (⟨[4, 1], some 10⟩, ⟨[8, 3], some 0⟩)

theorem edge10_valid : Ready edge10.1 ∧ stepWord edge10.1 = edge10.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative035.row05.initial Agent104.DFASafety.NativeSamples.Negative035.row05.tail
    Agent104.DFASafety.NativeSamples.Negative035.row05_checked edge10 (by decide +kernel)

/-- Saved implication index 467. -/
def edge11 : Word × Word := (⟨[4, 1], some 12⟩, ⟨[8, 3], some 4⟩)

theorem edge11_valid : Ready edge11.1 ∧ stepWord edge11.1 = edge11.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative020.row08.initial Agent104.DFASafety.NativeSamples.Negative020.row08.tail
    Agent104.DFASafety.NativeSamples.Negative020.row08_checked edge11 (by decide +kernel)

/-- Saved implication index 468. -/
def edge12 : Word × Word := (⟨[4, 1], some 14⟩, ⟨[8, 3], some 8⟩)

theorem edge12_valid : Ready edge12.1 ∧ stepWord edge12.1 = edge12.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative035.row07.initial Agent104.DFASafety.NativeSamples.Negative035.row07.tail
    Agent104.DFASafety.NativeSamples.Negative035.row07_checked edge12 (by decide +kernel)

/-- Saved implication index 469. -/
def edge13 : Word × Word := (⟨[4, 1], some 16⟩, ⟨[8, 3], some 12⟩)

theorem edge13_valid : Ready edge13.1 ∧ stepWord edge13.1 = edge13.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative020.row09.initial Agent104.DFASafety.NativeSamples.Negative020.row09.tail
    Agent104.DFASafety.NativeSamples.Negative020.row09_checked edge13 (by decide +kernel)

/-- Saved implication index 470. -/
def edge14 : Word × Word := (⟨[4, 1], some 18⟩, ⟨[8, 3], some 16⟩)

theorem edge14_valid : Ready edge14.1 ∧ stepWord edge14.1 = edge14.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative035.row09.initial Agent104.DFASafety.NativeSamples.Negative035.row09.tail
    Agent104.DFASafety.NativeSamples.Negative035.row09_checked edge14 (by decide +kernel)

/-- Saved implication index 471. -/
def edge15 : Word × Word := (⟨[4, 10], some 0⟩, ⟨[9, 0], some 2⟩)

theorem edge15_valid : Ready edge15.1 ∧ stepWord edge15.1 = edge15.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative035.row15.initial Agent104.DFASafety.NativeSamples.Negative035.row15.tail
    Agent104.DFASafety.NativeSamples.Negative035.row15_checked edge15 (by decide +kernel)

/-- Saved implication index 472. -/
def edge16 : Word × Word := (⟨[4, 10], some 2⟩, ⟨[9, 0], some 6⟩)

theorem edge16_valid : Ready edge16.1 ∧ stepWord edge16.1 = edge16.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative035.row16.initial Agent104.DFASafety.NativeSamples.Negative035.row16.tail
    Agent104.DFASafety.NativeSamples.Negative035.row16_checked edge16 (by decide +kernel)

/-- Saved implication index 473. -/
def edge17 : Word × Word := (⟨[4, 10], some 8⟩, ⟨[9, 0], some 18⟩)

theorem edge17_valid : Ready edge17.1 ∧ stepWord edge17.1 = edge17.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative035.row17.initial Agent104.DFASafety.NativeSamples.Negative035.row17.tail
    Agent104.DFASafety.NativeSamples.Negative035.row17_checked edge17 (by decide +kernel)

/-- Saved implication index 474. -/
def edge18 : Word × Word := (⟨[4, 10], some 10⟩, ⟨[9, 1], some 2⟩)

theorem edge18_valid : Ready edge18.1 ∧ stepWord edge18.1 = edge18.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative035.row18.initial Agent104.DFASafety.NativeSamples.Negative035.row18.tail
    Agent104.DFASafety.NativeSamples.Negative035.row18_checked edge18 (by decide +kernel)

/-- Saved implication index 475. -/
def edge19 : Word × Word := (⟨[4, 10], some 16⟩, ⟨[9, 1], some 14⟩)

theorem edge19_valid : Ready edge19.1 ∧ stepWord edge19.1 = edge19.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative035.row19.initial Agent104.DFASafety.NativeSamples.Negative035.row19.tail
    Agent104.DFASafety.NativeSamples.Negative035.row19_checked edge19 (by decide +kernel)

/-- Saved implication index 476. -/
def edge20 : Word × Word := (⟨[4, 10], some 18⟩, ⟨[9, 1], some 18⟩)

theorem edge20_valid : Ready edge20.1 ∧ stepWord edge20.1 = edge20.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative035.row20.initial Agent104.DFASafety.NativeSamples.Negative035.row20.tail
    Agent104.DFASafety.NativeSamples.Negative035.row20_checked edge20 (by decide +kernel)

/-- Saved implication index 477. -/
def edge21 : Word × Word := (⟨[4, 10], none⟩, ⟨[9, 1], none⟩)

theorem edge21_valid : Ready edge21.1 ∧ stepWord edge21.1 = edge21.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative035.row21.initial Agent104.DFASafety.NativeSamples.Negative035.row21.tail
    Agent104.DFASafety.NativeSamples.Negative035.row21_checked edge21 (by decide +kernel)

/-- Saved implication index 478. -/
def edge22 : Word × Word := (⟨[4, 11], some 0⟩, ⟨[9, 2], some 2⟩)

theorem edge22_valid : Ready edge22.1 ∧ stepWord edge22.1 = edge22.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative035.row22.initial Agent104.DFASafety.NativeSamples.Negative035.row22.tail
    Agent104.DFASafety.NativeSamples.Negative035.row22_checked edge22 (by decide +kernel)

/-- Saved implication index 479. -/
def edge23 : Word × Word := (⟨[4, 11], some 2⟩, ⟨[9, 2], some 6⟩)

theorem edge23_valid : Ready edge23.1 ∧ stepWord edge23.1 = edge23.2 := by
  exact badChain_edge Agent104.DFASafety.NativeSamples.Negative035.row23.initial Agent104.DFASafety.NativeSamples.Negative035.row23.tail
    Agent104.DFASafety.NativeSamples.Negative035.row23_checked edge23 (by decide +kernel)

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
end Agent104.DFASafety.NativeSamples.Edges019
