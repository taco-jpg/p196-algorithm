import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core
import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.Checks

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Negative041
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved negative index 889. -/
def row00 : NegativeWitness := ⟨⟨[4, 5], some 16⟩, [⟨[8, 11], some 12⟩, ⟨[17, 3], some 6⟩, ⟨[8, 11, 9], none⟩, ⟨[17, 3, 0], none⟩, ⟨[8, 11, 3], some 0⟩, ⟨[17, 2, 7], some 0⟩, ⟨[8, 10, 9, 7], none⟩, ⟨[17, 0, 9, 15], none⟩, ⟨[8, 8, 10, 5], some 12⟩, ⟨[16, 17, 0, 12], some 4⟩, ⟨[7, 15, 8, 3, 7], none⟩, ⟨[15, 10, 17, 6, 14], none⟩, ⟨[6, 7, 9, 14, 11], some 10⟩, ⟨[12, 15, 9, 9, 4], some 2⟩, ⟨[3, 9, 5, 9, 14, 6], none⟩, ⟨[6, 18, 11, 9, 8, 13], none⟩, ⟨[13, 17, 3, 9, 18, 7], none⟩, ⟨[4, 12, 11, 13, 8, 16], some 14⟩, ⟨[9, 5, 4, 7, 18, 13], some 10⟩, ⟨[18, 10, 8, 15, 17, 8], some 2⟩, ⟨[9, 10, 9, 14, 14, 16, 10], none⟩, ⟨[10, 0, 1, 5, 10, 12, 8], some 2⟩, ⟨[1, 1, 1, 6, 6, 4, 11, 10], none⟩, ⟨[2, 2, 2, 12, 12, 9, 3, 2], none⟩, ⟨[4, 4, 5, 5, 5, 9, 7, 4], none⟩]⟩

theorem row00_checked :
    checkBadChain row00.initial row00.tail = true := by
  decide +kernel

/-- Saved negative index 890. -/
def row01 : NegativeWitness := ⟨⟨[4, 5], some 18⟩, [⟨[8, 11], some 16⟩, ⟨[17, 3], some 14⟩, ⟨[8, 11, 8], none⟩, ⟨[17, 2, 17], none⟩, ⟨[8, 10, 10], some 16⟩, ⟨[17, 1, 2], some 14⟩, ⟨[8, 9, 3, 7], none⟩]⟩

theorem row01_checked :
    checkBadChain row01.initial row01.tail = true := by
  decide +kernel

/-- Saved negative index 891. -/
def row02 : NegativeWitness := ⟨⟨[4, 5], none⟩, []⟩

theorem row02_checked :
    checkBadChain row02.initial row02.tail = true := by
  decide +kernel

/-- Saved negative index 892. -/
def row03 : NegativeWitness := ⟨⟨[4, 5, 7], none⟩, []⟩

theorem row03_checked :
    checkBadChain row03.initial row03.tail = true := by
  decide +kernel

/-- Saved negative index 893. -/
def row04 : NegativeWitness := ⟨⟨[4, 5, 8], none⟩, []⟩

theorem row04_checked :
    checkBadChain row04.initial row04.tail = true := by
  decide +kernel

/-- Saved negative index 894. -/
def row05 : NegativeWitness := ⟨⟨[4, 6], some 0⟩, []⟩

theorem row05_checked :
    checkBadChain row05.initial row05.tail = true := by
  decide +kernel

/-- Saved negative index 895. -/
def row06 : NegativeWitness := ⟨⟨[4, 6], some 2⟩, []⟩

theorem row06_checked :
    checkBadChain row06.initial row06.tail = true := by
  decide +kernel

/-- Saved negative index 896. -/
def row07 : NegativeWitness := ⟨⟨[4, 6], some 8⟩, []⟩

theorem row07_checked :
    checkBadChain row07.initial row07.tail = true := by
  decide +kernel

/-- Saved negative index 897. -/
def row08 : NegativeWitness := ⟨⟨[4, 6], some 14⟩, [⟨[8, 13], some 8⟩, ⟨[17, 6], some 18⟩, ⟨[8, 14, 15], none⟩, ⟨[17, 9, 12], none⟩, ⟨[8, 8, 3], some 6⟩]⟩

theorem row08_checked :
    checkBadChain row08.initial row08.tail = true := by
  decide +kernel

/-- Saved negative index 898. -/
def row09 : NegativeWitness := ⟨⟨[4, 6], some 16⟩, [⟨[8, 13], some 12⟩, ⟨[17, 7], some 6⟩, ⟨[8, 15, 13], none⟩, ⟨[17, 11, 8], none⟩, ⟨[8, 10, 10], some 16⟩, ⟨[17, 1, 2], some 14⟩, ⟨[8, 9, 3, 7], none⟩]⟩

theorem row09_checked :
    checkBadChain row09.initial row09.tail = true := by
  decide +kernel

/-- Saved negative index 899. -/
def row10 : NegativeWitness := ⟨⟨[4, 6], none⟩, []⟩

theorem row10_checked :
    checkBadChain row10.initial row10.tail = true := by
  decide +kernel

/-- Saved negative index 900. -/
def row11 : NegativeWitness := ⟨⟨[4, 6, 0], none⟩, []⟩

theorem row11_checked :
    checkBadChain row11.initial row11.tail = true := by
  decide +kernel

/-- Saved negative index 901. -/
def row12 : NegativeWitness := ⟨⟨[4, 6, 1], none⟩, []⟩

theorem row12_checked :
    checkBadChain row12.initial row12.tail = true := by
  decide +kernel

/-- Saved negative index 902. -/
def row13 : NegativeWitness := ⟨⟨[4, 6, 2], none⟩, []⟩

theorem row13_checked :
    checkBadChain row13.initial row13.tail = true := by
  decide +kernel

/-- Saved negative index 903. -/
def row14 : NegativeWitness := ⟨⟨[4, 6, 4], none⟩, []⟩

theorem row14_checked :
    checkBadChain row14.initial row14.tail = true := by
  decide +kernel

/-- Saved negative index 904. -/
def row15 : NegativeWitness := ⟨⟨[4, 6, 7], none⟩, []⟩

theorem row15_checked :
    checkBadChain row15.initial row15.tail = true := by
  decide +kernel

/-- Saved negative index 905. -/
def row16 : NegativeWitness := ⟨⟨[4, 6, 7, 7], none⟩, []⟩

theorem row16_checked :
    checkBadChain row16.initial row16.tail = true := by
  decide +kernel

/-- Saved negative index 906. -/
def row17 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨101, by decide⟩

theorem row17_checked :
    checkBadChain row17.initial row17.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨101, by decide⟩

/-- Saved negative index 907. -/
def row18 : NegativeWitness := ⟨⟨[4, 7], some 4⟩, []⟩

theorem row18_checked :
    checkBadChain row18.initial row18.tail = true := by
  decide +kernel

/-- Saved negative index 908. -/
def row19 : NegativeWitness := ⟨⟨[4, 7], some 8⟩, []⟩

theorem row19_checked :
    checkBadChain row19.initial row19.tail = true := by
  decide +kernel

/-- Saved negative index 909. -/
def row20 : NegativeWitness := ⟨⟨[4, 7], some 10⟩, [⟨[8, 15], some 0⟩, ⟨[17, 10], some 2⟩, ⟨[8, 9, 3], none⟩]⟩

theorem row20_checked :
    checkBadChain row20.initial row20.tail = true := by
  decide +kernel

/-- Saved negative index 910. -/
def row21 : NegativeWitness := ⟨⟨[4, 7], some 12⟩, [⟨[8, 15], some 4⟩, ⟨[17, 10], some 10⟩, ⟨[8, 9, 2], none⟩]⟩

theorem row21_checked :
    checkBadChain row21.initial row21.tail = true := by
  decide +kernel

/-- Saved negative index 911. -/
def row22 : NegativeWitness := ⟨⟨[4, 7], some 14⟩, [⟨[8, 15], some 8⟩, ⟨[17, 10], some 18⟩, ⟨[8, 9, 10], none⟩, ⟨[17, 9, 1], none⟩, ⟨[8, 7, 11], some 2⟩, ⟨[16, 15, 2], some 6⟩, ⟨[7, 13, 8, 8], none⟩, ⟨[15, 6, 17, 16], none⟩, ⟨[6, 12, 14, 15], some 14⟩, ⟨[13, 5, 10, 12], some 10⟩, ⟨[4, 9, 6, 4, 4], none⟩]⟩

theorem row22_checked :
    checkBadChain row22.initial row22.tail = true := by
  decide +kernel

/-- Saved negative index 912. -/
def row23 : NegativeWitness := ⟨⟨[4, 7], some 16⟩, [⟨[8, 15], some 12⟩, ⟨[17, 11], some 6⟩, ⟨[8, 10, 8], none⟩, ⟨[17, 0, 17], none⟩, ⟨[8, 8, 8], some 16⟩, ⟨[16, 16, 17], some 12⟩, ⟨[7, 14, 15, 11], none⟩, ⟨[15, 9, 12, 4], none⟩, ⟨[6, 6, 3, 7], some 8⟩]⟩

theorem row23_checked :
    checkBadChain row23.initial row23.tail = true := by
  decide +kernel

def rows : List NegativeWitness := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23]

def savedWords : List Word := [⟨[4, 5], some 16⟩, ⟨[4, 5], some 18⟩, ⟨[4, 5], none⟩, ⟨[4, 5, 7], none⟩, ⟨[4, 5, 8], none⟩, ⟨[4, 6], some 0⟩, ⟨[4, 6], some 2⟩, ⟨[4, 6], some 8⟩, ⟨[4, 6], some 14⟩, ⟨[4, 6], some 16⟩, ⟨[4, 6], none⟩, ⟨[4, 6, 0], none⟩, ⟨[4, 6, 1], none⟩, ⟨[4, 6, 2], none⟩, ⟨[4, 6, 4], none⟩, ⟨[4, 6, 7], none⟩, ⟨[4, 6, 7, 7], none⟩, ⟨[4, 7], some 0⟩, ⟨[4, 7], some 4⟩, ⟨[4, 7], some 8⟩, ⟨[4, 7], some 10⟩, ⟨[4, 7], some 12⟩, ⟨[4, 7], some 14⟩, ⟨[4, 7], some 16⟩]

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
end Agent104.DFASafety.NativeSamples.Negative041
