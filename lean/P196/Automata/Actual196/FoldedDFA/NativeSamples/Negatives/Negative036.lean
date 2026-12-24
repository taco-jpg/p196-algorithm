import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core
import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.Checks

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Negative036
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved negative index 799. -/
def row00 : NegativeWitness := ⟨⟨[4, 11], some 4⟩, [⟨[9, 2], some 10⟩, ⟨[18, 5], some 0⟩, ⟨[9, 14, 5], none⟩, ⟨[10, 4, 10], some 10⟩, ⟨[1, 5, 5, 2], none⟩]⟩

theorem row00_checked :
    checkBadChain row00.initial row00.tail = true := by
  decide +kernel

/-- Saved negative index 800. -/
def row01 : NegativeWitness := ⟨⟨[4, 11], some 8⟩, [⟨[9, 2], some 18⟩, ⟨[18, 5], some 16⟩, ⟨[9, 14, 12], none⟩, ⟨[10, 4, 8], some 6⟩, ⟨[1, 5, 12, 14], none⟩, ⟨[2, 11, 5, 10], none⟩, ⟨[5, 2, 12, 1], none⟩, ⟨[10, 5, 4, 3], none⟩, ⟨[1, 6, 9, 7], some 6⟩]⟩

theorem row01_checked :
    checkBadChain row01.initial row01.tail = true := by
  decide +kernel

/-- Saved negative index 801. -/
def row02 : NegativeWitness := ⟨⟨[4, 11], some 10⟩, [⟨[9, 3], some 2⟩]⟩

theorem row02_checked :
    checkBadChain row02.initial row02.tail = true := by
  decide +kernel

/-- Saved negative index 802. -/
def row03 : NegativeWitness := ⟨⟨[4, 11], some 12⟩, [⟨[9, 3], some 6⟩]⟩

theorem row03_checked :
    checkBadChain row03.initial row03.tail = true := by
  decide +kernel

/-- Saved negative index 803. -/
def row04 : NegativeWitness := ⟨⟨[4, 11], some 16⟩, [⟨[9, 3], some 14⟩, ⟨[18, 7], some 8⟩, ⟨[9, 16, 15], none⟩, ⟨[10, 6, 13], some 12⟩, ⟨[1, 7, 10, 7], none⟩, ⟨[2, 15, 0, 15], none⟩, ⟨[5, 10, 2, 11], none⟩, ⟨[11, 0, 6, 3], none⟩, ⟨[2, 2, 6, 9], some 6⟩]⟩

theorem row04_checked :
    checkBadChain row04.initial row04.tail = true := by
  decide +kernel

/-- Saved negative index 804. -/
def row05 : NegativeWitness := ⟨⟨[4, 11], some 18⟩, [⟨[9, 3], some 18⟩, ⟨[18, 7], some 16⟩, ⟨[9, 16, 14], none⟩, ⟨[10, 6, 12], some 10⟩, ⟨[1, 7, 9, 4], none⟩]⟩

theorem row05_checked :
    checkBadChain row05.initial row05.tail = true := by
  decide +kernel

/-- Saved negative index 805. -/
def row06 : NegativeWitness := ⟨⟨[4, 11], none⟩, [⟨[9, 3], none⟩]⟩

theorem row06_checked :
    checkBadChain row06.initial row06.tail = true := by
  decide +kernel

/-- Saved negative index 806. -/
def row07 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨60, by decide⟩

theorem row07_checked :
    checkBadChain row07.initial row07.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨60, by decide⟩

/-- Saved negative index 807. -/
def row08 : NegativeWitness := ⟨⟨[4, 12], some 0⟩, [⟨[9, 4], some 2⟩]⟩

theorem row08_checked :
    checkBadChain row08.initial row08.tail = true := by
  decide +kernel

/-- Saved negative index 808. -/
def row09 : NegativeWitness := ⟨⟨[4, 12], some 2⟩, [⟨[9, 4], some 6⟩]⟩

theorem row09_checked :
    checkBadChain row09.initial row09.tail = true := by
  decide +kernel

/-- Saved negative index 809. -/
def row10 : NegativeWitness := ⟨⟨[4, 12], some 8⟩, [⟨[9, 4], some 18⟩, ⟨[18, 9], some 16⟩, ⟨[9, 9, 7], none⟩]⟩

theorem row10_checked :
    checkBadChain row10.initial row10.tail = true := by
  decide +kernel

/-- Saved negative index 810. -/
def row11 : NegativeWitness := ⟨⟨[4, 12], some 10⟩, [⟨[9, 5], some 2⟩]⟩

theorem row11_checked :
    checkBadChain row11.initial row11.tail = true := by
  decide +kernel

/-- Saved negative index 811. -/
def row12 : NegativeWitness := ⟨⟨[4, 12], some 12⟩, [⟨[9, 5], some 6⟩]⟩

theorem row12_checked :
    checkBadChain row12.initial row12.tail = true := by
  decide +kernel

/-- Saved negative index 812. -/
def row13 : NegativeWitness := ⟨⟨[4, 12], some 14⟩, [⟨[9, 5], some 10⟩, ⟨[18, 11], some 0⟩, ⟨[9, 11, 2], none⟩, ⟨[10, 1, 4], some 4⟩, ⟨[1, 2, 5, 8], none⟩]⟩

theorem row13_checked :
    checkBadChain row13.initial row13.tail = true := by
  decide +kernel

/-- Saved negative index 813. -/
def row14 : NegativeWitness := ⟨⟨[4, 12], some 16⟩, [⟨[9, 5], some 14⟩, ⟨[18, 11], some 8⟩, ⟨[9, 11, 10], none⟩, ⟨[10, 1, 3], some 2⟩, ⟨[1, 2, 4, 5], none⟩]⟩

theorem row14_checked :
    checkBadChain row14.initial row14.tail = true := by
  decide +kernel

/-- Saved negative index 814. -/
def row15 : NegativeWitness := ⟨⟨[4, 12], some 18⟩, [⟨[9, 5], some 18⟩, ⟨[18, 11], some 16⟩, ⟨[9, 11, 9], none⟩, ⟨[10, 1, 2], some 0⟩, ⟨[1, 2, 3, 2], none⟩]⟩

theorem row15_checked :
    checkBadChain row15.initial row15.tail = true := by
  decide +kernel

/-- Saved negative index 815. -/
def row16 : NegativeWitness := ⟨⟨[4, 12], none⟩, [⟨[9, 5], none⟩]⟩

theorem row16_checked :
    checkBadChain row16.initial row16.tail = true := by
  decide +kernel

/-- Saved negative index 816. -/
def row17 : NegativeWitness := ⟨⟨[4, 13], some 0⟩, [⟨[9, 6], some 2⟩]⟩

theorem row17_checked :
    checkBadChain row17.initial row17.tail = true := by
  decide +kernel

/-- Saved negative index 817. -/
def row18 : NegativeWitness := ⟨⟨[4, 13], some 2⟩, [⟨[9, 6], some 6⟩]⟩

theorem row18_checked :
    checkBadChain row18.initial row18.tail = true := by
  decide +kernel

/-- Saved negative index 818. -/
def row19 : NegativeWitness := ⟨⟨[4, 13], some 6⟩, [⟨[9, 6], some 14⟩, ⟨[18, 13], some 8⟩, ⟨[9, 13, 12], none⟩, ⟨[10, 3, 7], some 6⟩, ⟨[1, 4, 10, 13], none⟩, ⟨[2, 9, 1, 8], none⟩]⟩

theorem row19_checked :
    checkBadChain row19.initial row19.tail = true := by
  decide +kernel

/-- Saved negative index 819. -/
def row20 : NegativeWitness := ⟨⟨[4, 13], some 10⟩, [⟨[9, 7], some 2⟩]⟩

theorem row20_checked :
    checkBadChain row20.initial row20.tail = true := by
  decide +kernel

/-- Saved negative index 820. -/
def row21 : NegativeWitness := ⟨⟨[4, 13], some 14⟩, [⟨[9, 7], some 10⟩, ⟨[18, 15], some 0⟩, ⟨[9, 15, 6], none⟩, ⟨[10, 5, 12], some 12⟩, ⟨[1, 6, 8, 6], none⟩]⟩

theorem row21_checked :
    checkBadChain row21.initial row21.tail = true := by
  decide +kernel

/-- Saved negative index 821. -/
def row22 : NegativeWitness := ⟨⟨[4, 13], some 16⟩, [⟨[9, 7], some 14⟩, ⟨[18, 15], some 8⟩, ⟨[9, 15, 14], none⟩, ⟨[10, 5, 11], some 10⟩, ⟨[1, 6, 7, 3], none⟩]⟩

theorem row22_checked :
    checkBadChain row22.initial row22.tail = true := by
  decide +kernel

def rows : List NegativeWitness := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22]

def savedWords : List Word := [⟨[4, 11], some 4⟩, ⟨[4, 11], some 8⟩, ⟨[4, 11], some 10⟩, ⟨[4, 11], some 12⟩, ⟨[4, 11], some 16⟩, ⟨[4, 11], some 18⟩, ⟨[4, 11], none⟩, ⟨[4, 11, 10], none⟩, ⟨[4, 12], some 0⟩, ⟨[4, 12], some 2⟩, ⟨[4, 12], some 8⟩, ⟨[4, 12], some 10⟩, ⟨[4, 12], some 12⟩, ⟨[4, 12], some 14⟩, ⟨[4, 12], some 16⟩, ⟨[4, 12], some 18⟩, ⟨[4, 12], none⟩, ⟨[4, 13], some 0⟩, ⟨[4, 13], some 2⟩, ⟨[4, 13], some 6⟩, ⟨[4, 13], some 10⟩, ⟨[4, 13], some 14⟩, ⟨[4, 13], some 16⟩]

theorem rows_checked :
    ∀ r ∈ rows, checkBadChain r.initial r.tail = true := by
  intro r hr
  change r ∈ [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22] at hr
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
end Agent104.DFASafety.NativeSamples.Negative036
