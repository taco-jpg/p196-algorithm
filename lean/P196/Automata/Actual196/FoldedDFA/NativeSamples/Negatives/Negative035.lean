import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core
import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.Checks

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Negative035
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved negative index 775. -/
def row00 : NegativeWitness := ⟨⟨[4, 0], some 18⟩, [⟨[8, 1], some 16⟩, ⟨[16, 3], some 12⟩, ⟨[7, 10, 6], none⟩, ⟨[15, 0, 13], none⟩, ⟨[6, 6, 4], some 8⟩]⟩

theorem row00_checked :
    checkBadChain row00.initial row00.tail = true := by
  decide +kernel

/-- Saved negative index 776. -/
def row01 : NegativeWitness := ⟨⟨[4, 0], none⟩, []⟩

theorem row01_checked :
    checkBadChain row01.initial row01.tail = true := by
  decide +kernel

/-- Saved negative index 777. -/
def row02 : NegativeWitness := ⟨⟨[4, 0, 7], none⟩, []⟩

theorem row02_checked :
    checkBadChain row02.initial row02.tail = true := by
  decide +kernel

/-- Saved negative index 778. -/
def row03 : NegativeWitness := ⟨⟨[4, 1], some 2⟩, []⟩

theorem row03_checked :
    checkBadChain row03.initial row03.tail = true := by
  decide +kernel

/-- Saved negative index 779. -/
def row04 : NegativeWitness := ⟨⟨[4, 1], some 8⟩, []⟩

theorem row04_checked :
    checkBadChain row04.initial row04.tail = true := by
  decide +kernel

/-- Saved negative index 780. -/
def row05 : NegativeWitness := ⟨⟨[4, 1], some 10⟩, [⟨[8, 3], some 0⟩]⟩

theorem row05_checked :
    checkBadChain row05.initial row05.tail = true := by
  decide +kernel

/-- Saved negative index 781. -/
def row06 : NegativeWitness := ⟨⟨[4, 1], some 12⟩, [⟨[8, 3], some 4⟩]⟩

theorem row06_checked :
    checkBadChain row06.initial row06.tail = true := by
  decide +kernel

/-- Saved negative index 782. -/
def row07 : NegativeWitness := ⟨⟨[4, 1], some 14⟩, [⟨[8, 3], some 8⟩]⟩

theorem row07_checked :
    checkBadChain row07.initial row07.tail = true := by
  decide +kernel

/-- Saved negative index 783. -/
def row08 : NegativeWitness := ⟨⟨[4, 1], some 16⟩, [⟨[8, 3], some 12⟩, ⟨[16, 7], some 4⟩, ⟨[7, 14, 11], none⟩, ⟨[15, 9, 4], none⟩, ⟨[6, 5, 14], some 8⟩, ⟨[12, 11, 8], some 18⟩, ⟨[3, 5, 10, 17], none⟩, ⟨[6, 11, 1, 16], none⟩, ⟨[13, 2, 4, 13], none⟩, ⟨[4, 6, 6, 8], some 8⟩]⟩

theorem row08_checked :
    checkBadChain row08.initial row08.tail = true := by
  decide +kernel

/-- Saved negative index 784. -/
def row09 : NegativeWitness := ⟨⟨[4, 1], some 18⟩, [⟨[8, 3], some 16⟩, ⟨[16, 7], some 12⟩, ⟨[7, 14, 10], none⟩, ⟨[15, 9, 2], none⟩, ⟨[6, 5, 12], some 4⟩, ⟨[12, 11, 4], some 10⟩, ⟨[3, 5, 6, 5], none⟩]⟩

theorem row09_checked :
    checkBadChain row09.initial row09.tail = true := by
  decide +kernel

/-- Saved negative index 785. -/
def row10 : NegativeWitness := ⟨⟨[4, 1], none⟩, []⟩

theorem row10_checked :
    checkBadChain row10.initial row10.tail = true := by
  decide +kernel

/-- Saved negative index 786. -/
def row11 : NegativeWitness := ⟨⟨[4, 1, 0], none⟩, []⟩

theorem row11_checked :
    checkBadChain row11.initial row11.tail = true := by
  decide +kernel

/-- Saved negative index 787. -/
def row12 : NegativeWitness := ⟨⟨[4, 1, 1], none⟩, []⟩

theorem row12_checked :
    checkBadChain row12.initial row12.tail = true := by
  decide +kernel

/-- Saved negative index 788. -/
def row13 : NegativeWitness := ⟨⟨[4, 1, 5], none⟩, []⟩

theorem row13_checked :
    checkBadChain row13.initial row13.tail = true := by
  decide +kernel

/-- Saved negative index 789. -/
def row14 : NegativeWitness := ⟨⟨[4, 1, 7], none⟩, []⟩

theorem row14_checked :
    checkBadChain row14.initial row14.tail = true := by
  decide +kernel

/-- Saved negative index 790. -/
def row15 : NegativeWitness := ⟨⟨[4, 10], some 0⟩, [⟨[9, 0], some 2⟩]⟩

theorem row15_checked :
    checkBadChain row15.initial row15.tail = true := by
  decide +kernel

/-- Saved negative index 791. -/
def row16 : NegativeWitness := ⟨⟨[4, 10], some 2⟩, [⟨[9, 0], some 6⟩]⟩

theorem row16_checked :
    checkBadChain row16.initial row16.tail = true := by
  decide +kernel

/-- Saved negative index 792. -/
def row17 : NegativeWitness := ⟨⟨[4, 10], some 8⟩, [⟨[9, 0], some 18⟩, ⟨[18, 1], some 16⟩, ⟨[9, 10, 8], none⟩, ⟨[10, 0, 9], some 16⟩, ⟨[1, 1, 10, 6], none⟩, ⟨[2, 3, 0, 13], none⟩, ⟨[4, 6, 1, 7], none⟩]⟩

theorem row17_checked :
    checkBadChain row17.initial row17.tail = true := by
  decide +kernel

/-- Saved negative index 793. -/
def row18 : NegativeWitness := ⟨⟨[4, 10], some 10⟩, [⟨[9, 1], some 2⟩]⟩

theorem row18_checked :
    checkBadChain row18.initial row18.tail = true := by
  decide +kernel

/-- Saved negative index 794. -/
def row19 : NegativeWitness := ⟨⟨[4, 10], some 16⟩, [⟨[9, 1], some 14⟩, ⟨[18, 3], some 8⟩, ⟨[9, 12, 11], none⟩, ⟨[10, 2, 5], some 4⟩, ⟨[1, 3, 7, 9], none⟩]⟩

theorem row19_checked :
    checkBadChain row19.initial row19.tail = true := by
  decide +kernel

/-- Saved negative index 795. -/
def row20 : NegativeWitness := ⟨⟨[4, 10], some 18⟩, [⟨[9, 1], some 18⟩, ⟨[18, 3], some 16⟩, ⟨[9, 12, 10], none⟩, ⟨[10, 2, 4], some 2⟩, ⟨[1, 3, 6, 6], none⟩]⟩

theorem row20_checked :
    checkBadChain row20.initial row20.tail = true := by
  decide +kernel

/-- Saved negative index 796. -/
def row21 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨44, by decide⟩

theorem row21_checked :
    checkBadChain row21.initial row21.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨44, by decide⟩

/-- Saved negative index 797. -/
def row22 : NegativeWitness := ⟨⟨[4, 11], some 0⟩, [⟨[9, 2], some 2⟩]⟩

theorem row22_checked :
    checkBadChain row22.initial row22.tail = true := by
  decide +kernel

/-- Saved negative index 798. -/
def row23 : NegativeWitness := ⟨⟨[4, 11], some 2⟩, [⟨[9, 2], some 6⟩]⟩

theorem row23_checked :
    checkBadChain row23.initial row23.tail = true := by
  decide +kernel

def rows : List NegativeWitness := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23]

def savedWords : List Word := [⟨[4, 0], some 18⟩, ⟨[4, 0], none⟩, ⟨[4, 0, 7], none⟩, ⟨[4, 1], some 2⟩, ⟨[4, 1], some 8⟩, ⟨[4, 1], some 10⟩, ⟨[4, 1], some 12⟩, ⟨[4, 1], some 14⟩, ⟨[4, 1], some 16⟩, ⟨[4, 1], some 18⟩, ⟨[4, 1], none⟩, ⟨[4, 1, 0], none⟩, ⟨[4, 1, 1], none⟩, ⟨[4, 1, 5], none⟩, ⟨[4, 1, 7], none⟩, ⟨[4, 10], some 0⟩, ⟨[4, 10], some 2⟩, ⟨[4, 10], some 8⟩, ⟨[4, 10], some 10⟩, ⟨[4, 10], some 16⟩, ⟨[4, 10], some 18⟩, ⟨[4, 10], none⟩, ⟨[4, 11], some 0⟩, ⟨[4, 11], some 2⟩]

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
end Agent104.DFASafety.NativeSamples.Negative035
