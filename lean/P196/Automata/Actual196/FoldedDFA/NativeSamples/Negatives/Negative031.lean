import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core
import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.Checks

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Negative031
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved negative index 679. -/
def row00 : NegativeWitness := ⟨⟨[3, 18], none⟩, [⟨[7, 17], none⟩, ⟨[15, 15], none⟩, ⟨[6, 12], some 12⟩, ⟨[13, 5], some 6⟩, ⟨[4, 9, 11], none⟩, ⟨[9, 9, 3], none⟩]⟩

theorem row00_checked :
    checkBadChain row00.initial row00.tail = true := by
  decide +kernel

/-- Saved negative index 680. -/
def row01 : NegativeWitness := ⟨⟨[3, 2], some 2⟩, []⟩

theorem row01_checked :
    checkBadChain row01.initial row01.tail = true := by
  decide +kernel

/-- Saved negative index 681. -/
def row02 : NegativeWitness := ⟨⟨[3, 2], some 8⟩, []⟩

theorem row02_checked :
    checkBadChain row02.initial row02.tail = true := by
  decide +kernel

/-- Saved negative index 682. -/
def row03 : NegativeWitness := ⟨⟨[3, 2], some 16⟩, [⟨[6, 5], some 12⟩, ⟨[12, 11], some 4⟩, ⟨[3, 5, 6], none⟩]⟩

theorem row03_checked :
    checkBadChain row03.initial row03.tail = true := by
  decide +kernel

/-- Saved negative index 683. -/
def row04 : NegativeWitness := ⟨⟨[3, 2], some 18⟩, [⟨[6, 5], some 16⟩, ⟨[12, 11], some 12⟩, ⟨[3, 5, 5], none⟩]⟩

theorem row04_checked :
    checkBadChain row04.initial row04.tail = true := by
  decide +kernel

/-- Saved negative index 684. -/
def row05 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨24, by decide⟩

theorem row05_checked :
    checkBadChain row05.initial row05.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨24, by decide⟩

/-- Saved negative index 685. -/
def row06 : NegativeWitness := ⟨⟨[3, 2, 1], none⟩, []⟩

theorem row06_checked :
    checkBadChain row06.initial row06.tail = true := by
  decide +kernel

/-- Saved negative index 686. -/
def row07 : NegativeWitness := ⟨⟨[3, 2, 2], some 2⟩, []⟩

theorem row07_checked :
    checkBadChain row07.initial row07.tail = true := by
  decide +kernel

/-- Saved negative index 687. -/
def row08 : NegativeWitness := ⟨⟨[3, 2, 2], none⟩, []⟩

theorem row08_checked :
    checkBadChain row08.initial row08.tail = true := by
  decide +kernel

/-- Saved negative index 688. -/
def row09 : NegativeWitness := ⟨⟨[3, 2, 7], none⟩, []⟩

theorem row09_checked :
    checkBadChain row09.initial row09.tail = true := by
  decide +kernel

/-- Saved negative index 689. -/
def row10 : NegativeWitness := ⟨⟨[3, 3], some 4⟩, []⟩

theorem row10_checked :
    checkBadChain row10.initial row10.tail = true := by
  decide +kernel

/-- Saved negative index 690. -/
def row11 : NegativeWitness := ⟨⟨[3, 3], some 6⟩, []⟩

theorem row11_checked :
    checkBadChain row11.initial row11.tail = true := by
  decide +kernel

/-- Saved negative index 691. -/
def row12 : NegativeWitness := ⟨⟨[3, 3], some 10⟩, [⟨[6, 7], some 0⟩]⟩

theorem row12_checked :
    checkBadChain row12.initial row12.tail = true := by
  decide +kernel

/-- Saved negative index 692. -/
def row13 : NegativeWitness := ⟨⟨[3, 3], some 14⟩, [⟨[6, 7], some 8⟩]⟩

theorem row13_checked :
    checkBadChain row13.initial row13.tail = true := by
  decide +kernel

/-- Saved negative index 693. -/
def row14 : NegativeWitness := ⟨⟨[3, 3], some 16⟩, [⟨[6, 7], some 12⟩, ⟨[12, 15], some 4⟩, ⟨[3, 9, 10], none⟩, ⟨[7, 9, 1], none⟩]⟩

theorem row14_checked :
    checkBadChain row14.initial row14.tail = true := by
  decide +kernel

/-- Saved negative index 694. -/
def row15 : NegativeWitness := ⟨⟨[3, 3], some 18⟩, [⟨[6, 7], some 16⟩, ⟨[12, 15], some 12⟩, ⟨[3, 9, 9], none⟩]⟩

theorem row15_checked :
    checkBadChain row15.initial row15.tail = true := by
  decide +kernel

/-- Saved negative index 695. -/
def row16 : NegativeWitness := ⟨⟨[3, 3], none⟩, []⟩

theorem row16_checked :
    checkBadChain row16.initial row16.tail = true := by
  decide +kernel

/-- Saved negative index 696. -/
def row17 : NegativeWitness := ⟨⟨[3, 3, 2], none⟩, []⟩

theorem row17_checked :
    checkBadChain row17.initial row17.tail = true := by
  decide +kernel

/-- Saved negative index 697. -/
def row18 : NegativeWitness := ⟨⟨[3, 4], some 0⟩, []⟩

theorem row18_checked :
    checkBadChain row18.initial row18.tail = true := by
  decide +kernel

/-- Saved negative index 698. -/
def row19 : NegativeWitness := ⟨⟨[3, 4], some 2⟩, []⟩

theorem row19_checked :
    checkBadChain row19.initial row19.tail = true := by
  decide +kernel

/-- Saved negative index 699. -/
def row20 : NegativeWitness := ⟨⟨[3, 4], some 6⟩, []⟩

theorem row20_checked :
    checkBadChain row20.initial row20.tail = true := by
  decide +kernel

/-- Saved negative index 700. -/
def row21 : NegativeWitness := ⟨⟨[3, 4], some 8⟩, []⟩

theorem row21_checked :
    checkBadChain row21.initial row21.tail = true := by
  decide +kernel

/-- Saved negative index 701. -/
def row22 : NegativeWitness := ⟨⟨[3, 4], some 10⟩, [⟨[6, 9], some 0⟩]⟩

theorem row22_checked :
    checkBadChain row22.initial row22.tail = true := by
  decide +kernel

/-- Saved negative index 702. -/
def row23 : NegativeWitness := ⟨⟨[3, 4], some 12⟩, [⟨[6, 9], some 4⟩]⟩

theorem row23_checked :
    checkBadChain row23.initial row23.tail = true := by
  decide +kernel

def rows : List NegativeWitness := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23]

def savedWords : List Word := [⟨[3, 18], none⟩, ⟨[3, 2], some 2⟩, ⟨[3, 2], some 8⟩, ⟨[3, 2], some 16⟩, ⟨[3, 2], some 18⟩, ⟨[3, 2], none⟩, ⟨[3, 2, 1], none⟩, ⟨[3, 2, 2], some 2⟩, ⟨[3, 2, 2], none⟩, ⟨[3, 2, 7], none⟩, ⟨[3, 3], some 4⟩, ⟨[3, 3], some 6⟩, ⟨[3, 3], some 10⟩, ⟨[3, 3], some 14⟩, ⟨[3, 3], some 16⟩, ⟨[3, 3], some 18⟩, ⟨[3, 3], none⟩, ⟨[3, 3, 2], none⟩, ⟨[3, 4], some 0⟩, ⟨[3, 4], some 2⟩, ⟨[3, 4], some 6⟩, ⟨[3, 4], some 8⟩, ⟨[3, 4], some 10⟩, ⟨[3, 4], some 12⟩]

theorem rows_checked :
    ∀ r ∈ rows, checkBadChain r.initial r.tail = true := by
  intro r hr
  change r ∈ [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23] at hr
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row00_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row01_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row02_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row03_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row04_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row05_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row06_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row07_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row08_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row09_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row10_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row11_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row12_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row13_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row14_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row15_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row16_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row17_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row18_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row19_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row20_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row21_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row22_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row23_checked
  cases hr

theorem initial_words_exact : rows.map (fun r => r.initial) = savedWords := by
  decide +kernel

theorem saved_words_rejected {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) :
    ∀ w ∈ savedWords, ¬ M.accepts w := by
  intro w hw
  apply checked_rows_rejected M hc hs rows rows_checked w
  rw [initial_words_exact]
  exact hw

#print axioms rows_checked
#print axioms initial_words_exact
#print axioms saved_words_rejected
end Agent104.DFASafety.NativeSamples.Negative031
