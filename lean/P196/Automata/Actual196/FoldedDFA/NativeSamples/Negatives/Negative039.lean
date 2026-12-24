import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core
import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.Checks

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Negative039
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved negative index 845. -/
def row00 : NegativeWitness := ⟨⟨[4, 18], some 2⟩, [⟨[9, 16], some 6⟩, ⟨[10, 6, 13], none⟩, ⟨[1, 7, 10], some 8⟩, ⟨[2, 15, 0], some 18⟩, ⟨[5, 10, 2], some 16⟩, ⟨[11, 0, 6], some 12⟩, ⟨[2, 2, 6, 9], none⟩]⟩

theorem row00_checked :
    checkBadChain row00.initial row00.tail = true := by
  decide +kernel

/-- Saved negative index 846. -/
def row01 : NegativeWitness := ⟨⟨[4, 18], some 10⟩, [⟨[9, 17], some 2⟩, ⟨[10, 7, 10], none⟩, ⟨[1, 8, 8], some 2⟩]⟩

theorem row01_checked :
    checkBadChain row01.initial row01.tail = true := by
  decide +kernel

/-- Saved negative index 847. -/
def row02 : NegativeWitness := ⟨⟨[4, 18], none⟩, [⟨[9, 17], none⟩, ⟨[10, 7], some 16⟩, ⟨[1, 8, 14], none⟩, ⟨[2, 17, 9], none⟩, ⟨[5, 15, 0], none⟩, ⟨[11, 10, 1], none⟩, ⟨[2, 3, 2], some 2⟩]⟩

theorem row02_checked :
    checkBadChain row02.initial row02.tail = true := by
  decide +kernel

/-- Saved negative index 848. -/
def row03 : NegativeWitness := ⟨⟨[4, 2], some 0⟩, []⟩

theorem row03_checked :
    checkBadChain row03.initial row03.tail = true := by
  decide +kernel

/-- Saved negative index 849. -/
def row04 : NegativeWitness := ⟨⟨[4, 2], some 2⟩, []⟩

theorem row04_checked :
    checkBadChain row04.initial row04.tail = true := by
  decide +kernel

/-- Saved negative index 850. -/
def row05 : NegativeWitness := ⟨⟨[4, 2], some 4⟩, []⟩

theorem row05_checked :
    checkBadChain row05.initial row05.tail = true := by
  decide +kernel

/-- Saved negative index 851. -/
def row06 : NegativeWitness := ⟨⟨[4, 2], some 6⟩, []⟩

theorem row06_checked :
    checkBadChain row06.initial row06.tail = true := by
  decide +kernel

/-- Saved negative index 852. -/
def row07 : NegativeWitness := ⟨⟨[4, 2], some 10⟩, [⟨[8, 5], some 0⟩]⟩

theorem row07_checked :
    checkBadChain row07.initial row07.tail = true := by
  decide +kernel

/-- Saved negative index 853. -/
def row08 : NegativeWitness := ⟨⟨[4, 2], some 12⟩, [⟨[8, 5], some 4⟩]⟩

theorem row08_checked :
    checkBadChain row08.initial row08.tail = true := by
  decide +kernel

/-- Saved negative index 854. -/
def row09 : NegativeWitness := ⟨⟨[4, 2], some 14⟩, [⟨[8, 5], some 8⟩]⟩

theorem row09_checked :
    checkBadChain row09.initial row09.tail = true := by
  decide +kernel

/-- Saved negative index 855. -/
def row10 : NegativeWitness := ⟨⟨[4, 2], some 16⟩, [⟨[8, 5], some 12⟩, ⟨[16, 11], some 4⟩, ⟨[7, 9, 6], none⟩]⟩

theorem row10_checked :
    checkBadChain row10.initial row10.tail = true := by
  decide +kernel

/-- Saved negative index 856. -/
def row11 : NegativeWitness := ⟨⟨[4, 2], some 18⟩, [⟨[8, 5], some 16⟩, ⟨[16, 11], some 12⟩, ⟨[7, 9, 5], none⟩]⟩

theorem row11_checked :
    checkBadChain row11.initial row11.tail = true := by
  decide +kernel

/-- Saved negative index 857. -/
def row12 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨10, by decide⟩

theorem row12_checked :
    checkBadChain row12.initial row12.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨10, by decide⟩

/-- Saved negative index 858. -/
def row13 : NegativeWitness := ⟨⟨[4, 2, 0], none⟩, []⟩

theorem row13_checked :
    checkBadChain row13.initial row13.tail = true := by
  decide +kernel

/-- Saved negative index 859. -/
def row14 : NegativeWitness := ⟨⟨[4, 2, 7], none⟩, []⟩

theorem row14_checked :
    checkBadChain row14.initial row14.tail = true := by
  decide +kernel

/-- Saved negative index 860. -/
def row15 : NegativeWitness := ⟨⟨[4, 2, 8], none⟩, []⟩

theorem row15_checked :
    checkBadChain row15.initial row15.tail = true := by
  decide +kernel

/-- Saved negative index 861. -/
def row16 : NegativeWitness := ⟨⟨[4, 3], some 0⟩, []⟩

theorem row16_checked :
    checkBadChain row16.initial row16.tail = true := by
  decide +kernel

/-- Saved negative index 862. -/
def row17 : NegativeWitness := ⟨⟨[4, 3], some 4⟩, []⟩

theorem row17_checked :
    checkBadChain row17.initial row17.tail = true := by
  decide +kernel

/-- Saved negative index 863. -/
def row18 : NegativeWitness := ⟨⟨[4, 3], some 8⟩, []⟩

theorem row18_checked :
    checkBadChain row18.initial row18.tail = true := by
  decide +kernel

/-- Saved negative index 864. -/
def row19 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨133, by decide⟩

theorem row19_checked :
    checkBadChain row19.initial row19.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨133, by decide⟩

/-- Saved negative index 865. -/
def row20 : NegativeWitness := ⟨⟨[4, 3], some 12⟩, [⟨[8, 7], some 4⟩]⟩

theorem row20_checked :
    checkBadChain row20.initial row20.tail = true := by
  decide +kernel

/-- Saved negative index 866. -/
def row21 : NegativeWitness := ⟨⟨[4, 3], some 14⟩, [⟨[8, 7], some 8⟩]⟩

theorem row21_checked :
    checkBadChain row21.initial row21.tail = true := by
  decide +kernel

def rows : List NegativeWitness := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21]

def savedWords : List Word := [⟨[4, 18], some 2⟩, ⟨[4, 18], some 10⟩, ⟨[4, 18], none⟩, ⟨[4, 2], some 0⟩, ⟨[4, 2], some 2⟩, ⟨[4, 2], some 4⟩, ⟨[4, 2], some 6⟩, ⟨[4, 2], some 10⟩, ⟨[4, 2], some 12⟩, ⟨[4, 2], some 14⟩, ⟨[4, 2], some 16⟩, ⟨[4, 2], some 18⟩, ⟨[4, 2], none⟩, ⟨[4, 2, 0], none⟩, ⟨[4, 2, 7], none⟩, ⟨[4, 2, 8], none⟩, ⟨[4, 3], some 0⟩, ⟨[4, 3], some 4⟩, ⟨[4, 3], some 8⟩, ⟨[4, 3], some 10⟩, ⟨[4, 3], some 12⟩, ⟨[4, 3], some 14⟩]

theorem rows_checked :
    ∀ r ∈ rows, checkBadChain r.initial r.tail = true := by
  intro r hr
  change r ∈ [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21] at hr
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
end Agent104.DFASafety.NativeSamples.Negative039
