import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Negative033
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved negative index 727. -/
def row00 : NegativeWitness := ⟨⟨[3, 6], some 2⟩, []⟩

theorem row00_checked :
    checkBadChain row00.initial row00.tail = true := by
  decide +kernel

/-- Saved negative index 728. -/
def row01 : NegativeWitness := ⟨⟨[3, 6], some 4⟩, []⟩

theorem row01_checked :
    checkBadChain row01.initial row01.tail = true := by
  decide +kernel

/-- Saved negative index 729. -/
def row02 : NegativeWitness := ⟨⟨[3, 6], some 8⟩, []⟩

theorem row02_checked :
    checkBadChain row02.initial row02.tail = true := by
  decide +kernel

/-- Saved negative index 730. -/
def row03 : NegativeWitness := ⟨⟨[3, 6], some 10⟩, [⟨[6, 13], some 0⟩, ⟨[13, 6], some 2⟩, ⟨[4, 10, 8], none⟩, ⟨[9, 0, 17], none⟩, ⟨[18, 1, 15], none⟩, ⟨[9, 10, 7], some 12⟩, ⟨[10, 0, 8, 10], none⟩, ⟨[1, 1, 8, 9], some 2⟩]⟩

theorem row03_checked :
    checkBadChain row03.initial row03.tail = true := by
  decide +kernel

/-- Saved negative index 731. -/
def row04 : NegativeWitness := ⟨⟨[3, 6], some 12⟩, [⟨[6, 13], some 4⟩, ⟨[13, 6], some 10⟩, ⟨[4, 10, 7], none⟩, ⟨[9, 0, 15], none⟩, ⟨[18, 1, 11], none⟩, ⟨[9, 10, 3], some 4⟩, ⟨[10, 0, 4, 7], none⟩, ⟨[1, 1, 4, 11], some 14⟩, ⟨[2, 2, 9, 3], some 10⟩, ⟨[4, 4, 18, 7], some 0⟩, ⟨[8, 9, 16, 15], some 0⟩, ⟨[17, 9, 13, 11], some 2⟩, ⟨[8, 8, 4, 6, 4], none⟩]⟩

theorem row04_checked :
    checkBadChain row04.initial row04.tail = true := by
  decide +kernel

/-- Saved negative index 732. -/
def row05 : NegativeWitness := ⟨⟨[3, 6], some 16⟩, [⟨[6, 13], some 12⟩, ⟨[13, 7], some 6⟩, ⟨[4, 11, 13], none⟩, ⟨[9, 3, 8], none⟩]⟩

theorem row05_checked :
    checkBadChain row05.initial row05.tail = true := by
  decide +kernel

/-- Saved negative index 733. -/
def row06 : NegativeWitness := ⟨⟨[3, 6], some 18⟩, [⟨[6, 13], some 16⟩, ⟨[13, 7], some 14⟩, ⟨[4, 11, 12], none⟩, ⟨[9, 3, 6], none⟩]⟩

theorem row06_checked :
    checkBadChain row06.initial row06.tail = true := by
  decide +kernel

/-- Saved negative index 734. -/
def row07 : NegativeWitness := ⟨⟨[3, 6], none⟩, []⟩

theorem row07_checked :
    checkBadChain row07.initial row07.tail = true := by
  decide +kernel

/-- Saved negative index 735. -/
def row08 : NegativeWitness := ⟨⟨[3, 7], some 0⟩, []⟩

theorem row08_checked :
    checkBadChain row08.initial row08.tail = true := by
  decide +kernel

/-- Saved negative index 736. -/
def row09 : NegativeWitness := ⟨⟨[3, 7], some 2⟩, []⟩

theorem row09_checked :
    checkBadChain row09.initial row09.tail = true := by
  decide +kernel

/-- Saved negative index 737. -/
def row10 : NegativeWitness := ⟨⟨[3, 7], some 10⟩, [⟨[6, 15], some 0⟩, ⟨[13, 10], some 2⟩, ⟨[4, 5, 3], none⟩]⟩

theorem row10_checked :
    checkBadChain row10.initial row10.tail = true := by
  decide +kernel

/-- Saved negative index 738. -/
def row11 : NegativeWitness := ⟨⟨[3, 7], some 12⟩, [⟨[6, 15], some 4⟩, ⟨[13, 10], some 10⟩, ⟨[4, 5, 2], none⟩]⟩

theorem row11_checked :
    checkBadChain row11.initial row11.tail = true := by
  decide +kernel

/-- Saved negative index 739. -/
def row12 : NegativeWitness := ⟨⟨[3, 7], some 14⟩, [⟨[6, 15], some 8⟩, ⟨[13, 10], some 18⟩, ⟨[4, 5, 10], none⟩, ⟨[8, 11, 1], none⟩, ⟨[17, 2, 3], none⟩, ⟨[8, 10, 5], some 6⟩, ⟨[17, 0, 11], some 12⟩, ⟨[8, 8, 2, 5], none⟩]⟩

theorem row12_checked :
    checkBadChain row12.initial row12.tail = true := by
  decide +kernel

/-- Saved negative index 740. -/
def row13 : NegativeWitness := ⟨⟨[3, 7], some 16⟩, [⟨[6, 15], some 12⟩, ⟨[13, 11], some 6⟩, ⟨[4, 6, 8], none⟩]⟩

theorem row13_checked :
    checkBadChain row13.initial row13.tail = true := by
  decide +kernel

/-- Saved negative index 741. -/
def row14 : NegativeWitness := ⟨⟨[3, 7], some 18⟩, [⟨[6, 15], some 16⟩, ⟨[13, 11], some 14⟩, ⟨[4, 6, 7], none⟩]⟩

theorem row14_checked :
    checkBadChain row14.initial row14.tail = true := by
  decide +kernel

/-- Saved negative index 742. -/
def row15 : NegativeWitness := ⟨⟨[3, 7], none⟩, []⟩

theorem row15_checked :
    checkBadChain row15.initial row15.tail = true := by
  decide +kernel

/-- Saved negative index 743. -/
def row16 : NegativeWitness := ⟨⟨[3, 7, 7], none⟩, []⟩

theorem row16_checked :
    checkBadChain row16.initial row16.tail = true := by
  decide +kernel

/-- Saved negative index 744. -/
def row17 : NegativeWitness := ⟨⟨[3, 8], some 2⟩, []⟩

theorem row17_checked :
    checkBadChain row17.initial row17.tail = true := by
  decide +kernel

/-- Saved negative index 745. -/
def row18 : NegativeWitness := ⟨⟨[3, 8], some 4⟩, []⟩

theorem row18_checked :
    checkBadChain row18.initial row18.tail = true := by
  decide +kernel

/-- Saved negative index 746. -/
def row19 : NegativeWitness := ⟨⟨[3, 8], some 6⟩, []⟩

theorem row19_checked :
    checkBadChain row19.initial row19.tail = true := by
  decide +kernel

/-- Saved negative index 747. -/
def row20 : NegativeWitness := ⟨⟨[3, 8], some 8⟩, []⟩

theorem row20_checked :
    checkBadChain row20.initial row20.tail = true := by
  decide +kernel

/-- Saved negative index 748. -/
def row21 : NegativeWitness := ⟨⟨[3, 8], some 10⟩, [⟨[6, 17], some 0⟩, ⟨[13, 14], some 2⟩, ⟨[4, 9, 7], none⟩]⟩

theorem row21_checked :
    checkBadChain row21.initial row21.tail = true := by
  decide +kernel

/-- Saved negative index 749. -/
def row22 : NegativeWitness := ⟨⟨[3, 8], some 18⟩, [⟨[6, 17], some 16⟩, ⟨[13, 15], some 14⟩, ⟨[4, 10, 11], none⟩, ⟨[9, 1, 4], none⟩]⟩

theorem row22_checked :
    checkBadChain row22.initial row22.tail = true := by
  decide +kernel

/-- Saved negative index 750. -/
def row23 : NegativeWitness := ⟨⟨[3, 8], none⟩, []⟩

theorem row23_checked :
    checkBadChain row23.initial row23.tail = true := by
  decide +kernel

def rows : List NegativeWitness := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23]

def savedWords : List Word := [⟨[3, 6], some 2⟩, ⟨[3, 6], some 4⟩, ⟨[3, 6], some 8⟩, ⟨[3, 6], some 10⟩, ⟨[3, 6], some 12⟩, ⟨[3, 6], some 16⟩, ⟨[3, 6], some 18⟩, ⟨[3, 6], none⟩, ⟨[3, 7], some 0⟩, ⟨[3, 7], some 2⟩, ⟨[3, 7], some 10⟩, ⟨[3, 7], some 12⟩, ⟨[3, 7], some 14⟩, ⟨[3, 7], some 16⟩, ⟨[3, 7], some 18⟩, ⟨[3, 7], none⟩, ⟨[3, 7, 7], none⟩, ⟨[3, 8], some 2⟩, ⟨[3, 8], some 4⟩, ⟨[3, 8], some 6⟩, ⟨[3, 8], some 8⟩, ⟨[3, 8], some 10⟩, ⟨[3, 8], some 18⟩, ⟨[3, 8], none⟩]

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
end Agent104.DFASafety.NativeSamples.Negative033
