import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Negative032
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved negative index 703. -/
def row00 : NegativeWitness := ⟨⟨[3, 4], some 14⟩, [⟨[6, 9], some 8⟩]⟩

theorem row00_checked :
    checkBadChain row00.initial row00.tail = true := by
  decide +kernel

/-- Saved negative index 704. -/
def row01 : NegativeWitness := ⟨⟨[3, 4], some 16⟩, [⟨[6, 9], some 12⟩, ⟨[13, 9], some 4⟩, ⟨[4, 3, 14], none⟩, ⟨[8, 7, 9], none⟩]⟩

theorem row01_checked :
    checkBadChain row01.initial row01.tail = true := by
  decide +kernel

/-- Saved negative index 705. -/
def row02 : NegativeWitness := ⟨⟨[3, 4], some 18⟩, [⟨[6, 9], some 16⟩, ⟨[13, 9], some 12⟩, ⟨[4, 4, 3], none⟩]⟩

theorem row02_checked :
    checkBadChain row02.initial row02.tail = true := by
  decide +kernel

/-- Saved negative index 706. -/
def row03 : NegativeWitness := ⟨⟨[3, 4], none⟩, []⟩

theorem row03_checked :
    checkBadChain row03.initial row03.tail = true := by
  decide +kernel

/-- Saved negative index 707. -/
def row04 : NegativeWitness := ⟨⟨[3, 4, 0], none⟩, []⟩

theorem row04_checked :
    checkBadChain row04.initial row04.tail = true := by
  decide +kernel

/-- Saved negative index 708. -/
def row05 : NegativeWitness := ⟨⟨[3, 4, 1], none⟩, []⟩

theorem row05_checked :
    checkBadChain row05.initial row05.tail = true := by
  decide +kernel

/-- Saved negative index 709. -/
def row06 : NegativeWitness := ⟨⟨[3, 4, 4], none⟩, []⟩

theorem row06_checked :
    checkBadChain row06.initial row06.tail = true := by
  decide +kernel

/-- Saved negative index 710. -/
def row07 : NegativeWitness := ⟨⟨[3, 4, 5], some 0⟩, []⟩

theorem row07_checked :
    checkBadChain row07.initial row07.tail = true := by
  decide +kernel

/-- Saved negative index 711. -/
def row08 : NegativeWitness := ⟨⟨[3, 4, 6], none⟩, []⟩

theorem row08_checked :
    checkBadChain row08.initial row08.tail = true := by
  decide +kernel

/-- Saved negative index 712. -/
def row09 : NegativeWitness := ⟨⟨[3, 4, 7], some 0⟩, []⟩

theorem row09_checked :
    checkBadChain row09.initial row09.tail = true := by
  decide +kernel

/-- Saved negative index 713. -/
def row10 : NegativeWitness := ⟨⟨[3, 4, 7], none⟩, []⟩

theorem row10_checked :
    checkBadChain row10.initial row10.tail = true := by
  decide +kernel

/-- Saved negative index 714. -/
def row11 : NegativeWitness := ⟨⟨[3, 5], some 6⟩, []⟩

theorem row11_checked :
    checkBadChain row11.initial row11.tail = true := by
  decide +kernel

/-- Saved negative index 715. -/
def row12 : NegativeWitness := ⟨⟨[3, 5], some 12⟩, [⟨[6, 11], some 4⟩, ⟨[13, 2], some 10⟩, ⟨[4, 6, 3], none⟩]⟩

theorem row12_checked :
    checkBadChain row12.initial row12.tail = true := by
  decide +kernel

/-- Saved negative index 716. -/
def row13 : NegativeWitness := ⟨⟨[3, 5], some 14⟩, [⟨[6, 11], some 8⟩, ⟨[13, 2], some 18⟩, ⟨[4, 6, 11], none⟩, ⟨[8, 13, 3], none⟩, ⟨[17, 6, 7], none⟩, ⟨[8, 14, 13], some 14⟩, ⟨[17, 9, 8], some 10⟩, ⟨[8, 7, 18, 9], none⟩, ⟨[16, 15, 17, 0], none⟩, ⟨[7, 13, 14, 8], some 0⟩, ⟨[15, 7, 9, 17], some 0⟩, ⟨[6, 13, 17, 7, 8], none⟩, ⟨[13, 7, 15, 15, 16], none⟩, ⟨[4, 11, 13, 12, 13], some 14⟩, ⟨[9, 3, 8, 6, 8], some 10⟩, ⟨[18, 6, 16, 12, 17], some 0⟩, ⟨[9, 15, 13, 10, 11, 8], none⟩, ⟨[10, 5, 10, 5, 3, 10], some 16⟩, ⟨[1, 6, 6, 6, 8, 4, 8], none⟩]⟩

theorem row13_checked :
    checkBadChain row13.initial row13.tail = true := by
  decide +kernel

/-- Saved negative index 717. -/
def row14 : NegativeWitness := ⟨⟨[3, 5], some 16⟩, [⟨[6, 11], some 12⟩, ⟨[13, 3], some 6⟩, ⟨[4, 7, 9], none⟩]⟩

theorem row14_checked :
    checkBadChain row14.initial row14.tail = true := by
  decide +kernel

/-- Saved negative index 718. -/
def row15 : NegativeWitness := ⟨⟨[3, 5], some 18⟩, [⟨[6, 11], some 16⟩, ⟨[13, 3], some 14⟩, ⟨[4, 7, 8], none⟩]⟩

theorem row15_checked :
    checkBadChain row15.initial row15.tail = true := by
  decide +kernel

/-- Saved negative index 719. -/
def row16 : NegativeWitness := ⟨⟨[3, 5], none⟩, []⟩

theorem row16_checked :
    checkBadChain row16.initial row16.tail = true := by
  decide +kernel

/-- Saved negative index 720. -/
def row17 : NegativeWitness := ⟨⟨[3, 5, 1], none⟩, []⟩

theorem row17_checked :
    checkBadChain row17.initial row17.tail = true := by
  decide +kernel

/-- Saved negative index 721. -/
def row18 : NegativeWitness := ⟨⟨[3, 5, 2], none⟩, []⟩

theorem row18_checked :
    checkBadChain row18.initial row18.tail = true := by
  decide +kernel

/-- Saved negative index 722. -/
def row19 : NegativeWitness := ⟨⟨[3, 5, 3], none⟩, []⟩

theorem row19_checked :
    checkBadChain row19.initial row19.tail = true := by
  decide +kernel

/-- Saved negative index 723. -/
def row20 : NegativeWitness := ⟨⟨[3, 5, 5], none⟩, []⟩

theorem row20_checked :
    checkBadChain row20.initial row20.tail = true := by
  decide +kernel

/-- Saved negative index 724. -/
def row21 : NegativeWitness := ⟨⟨[3, 5, 7], some 0⟩, []⟩

theorem row21_checked :
    checkBadChain row21.initial row21.tail = true := by
  decide +kernel

/-- Saved negative index 725. -/
def row22 : NegativeWitness := ⟨⟨[3, 5, 7], none⟩, []⟩

theorem row22_checked :
    checkBadChain row22.initial row22.tail = true := by
  decide +kernel

/-- Saved negative index 726. -/
def row23 : NegativeWitness := ⟨⟨[3, 6], some 0⟩, []⟩

theorem row23_checked :
    checkBadChain row23.initial row23.tail = true := by
  decide +kernel

def rows : List NegativeWitness := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23]

def savedWords : List Word := [⟨[3, 4], some 14⟩, ⟨[3, 4], some 16⟩, ⟨[3, 4], some 18⟩, ⟨[3, 4], none⟩, ⟨[3, 4, 0], none⟩, ⟨[3, 4, 1], none⟩, ⟨[3, 4, 4], none⟩, ⟨[3, 4, 5], some 0⟩, ⟨[3, 4, 6], none⟩, ⟨[3, 4, 7], some 0⟩, ⟨[3, 4, 7], none⟩, ⟨[3, 5], some 6⟩, ⟨[3, 5], some 12⟩, ⟨[3, 5], some 14⟩, ⟨[3, 5], some 16⟩, ⟨[3, 5], some 18⟩, ⟨[3, 5], none⟩, ⟨[3, 5, 1], none⟩, ⟨[3, 5, 2], none⟩, ⟨[3, 5, 3], none⟩, ⟨[3, 5, 5], none⟩, ⟨[3, 5, 7], some 0⟩, ⟨[3, 5, 7], none⟩, ⟨[3, 6], some 0⟩]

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
end Agent104.DFASafety.NativeSamples.Negative032
