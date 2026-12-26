import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core
import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.Checks

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Negative042
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved negative index 913. -/
def row00 : NegativeWitness := ⟨⟨[4, 7], some 18⟩, [⟨[8, 15], some 16⟩, ⟨[17, 11], some 14⟩, ⟨[8, 10, 7], none⟩, ⟨[17, 0, 15], none⟩, ⟨[8, 8, 6], some 12⟩, ⟨[16, 16, 13], some 4⟩, ⟨[7, 14, 11, 8], none⟩, ⟨[15, 9, 3, 17], none⟩, ⟨[6, 5, 13, 11], some 16⟩, ⟨[12, 11, 7, 4], some 14⟩, ⟨[3, 5, 9, 11, 9], none⟩, ⟨[6, 11, 9, 3, 0], none⟩, ⟨[13, 2, 9, 7, 0], none⟩, ⟨[4, 6, 11, 16, 7], some 0⟩, ⟨[8, 13, 3, 13, 15], some 0⟩, ⟨[17, 6, 8, 7, 11], some 2⟩, ⟨[8, 14, 14, 15, 9, 4], none⟩, ⟨[17, 9, 10, 11, 9, 9], none⟩, ⟨[8, 8, 1, 3, 2, 0], some 0⟩]⟩

theorem row00_checked :
    checkBadChain row00.initial row00.tail = true := by
  decide +kernel

/-- Saved negative index 914. -/
def row01 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨154, by decide⟩

theorem row01_checked :
    checkBadChain row01.initial row01.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨154, by decide⟩

/-- Saved negative index 915. -/
def row02 : NegativeWitness := ⟨⟨[4, 7, 1], none⟩, []⟩

theorem row02_checked :
    checkBadChain row02.initial row02.tail = true := by
  decide +kernel

/-- Saved negative index 916. -/
def row03 : NegativeWitness := ⟨⟨[4, 7, 2], none⟩, []⟩

theorem row03_checked :
    checkBadChain row03.initial row03.tail = true := by
  decide +kernel

/-- Saved negative index 917. -/
def row04 : NegativeWitness := ⟨⟨[4, 7, 3], none⟩, []⟩

theorem row04_checked :
    checkBadChain row04.initial row04.tail = true := by
  decide +kernel

/-- Saved negative index 918. -/
def row05 : NegativeWitness := ⟨⟨[4, 7, 4], none⟩, []⟩

theorem row05_checked :
    checkBadChain row05.initial row05.tail = true := by
  decide +kernel

/-- Saved negative index 919. -/
def row06 : NegativeWitness := ⟨⟨[4, 7, 6], none⟩, []⟩

theorem row06_checked :
    checkBadChain row06.initial row06.tail = true := by
  decide +kernel

/-- Saved negative index 920. -/
def row07 : NegativeWitness := ⟨⟨[4, 7, 7], none⟩, []⟩

theorem row07_checked :
    checkBadChain row07.initial row07.tail = true := by
  decide +kernel

/-- Saved negative index 921. -/
def row08 : NegativeWitness := ⟨⟨[4, 7, 8], none⟩, []⟩

theorem row08_checked :
    checkBadChain row08.initial row08.tail = true := by
  decide +kernel

/-- Saved negative index 922. -/
def row09 : NegativeWitness := ⟨⟨[4, 8], some 4⟩, []⟩

theorem row09_checked :
    checkBadChain row09.initial row09.tail = true := by
  decide +kernel

/-- Saved negative index 923. -/
def row10 : NegativeWitness := ⟨⟨[4, 8], some 8⟩, []⟩

theorem row10_checked :
    checkBadChain row10.initial row10.tail = true := by
  decide +kernel

/-- Saved negative index 924. -/
def row11 : NegativeWitness := ⟨⟨[4, 8], none⟩, []⟩

theorem row11_checked :
    checkBadChain row11.initial row11.tail = true := by
  decide +kernel

/-- Saved negative index 925. -/
def row12 : NegativeWitness := ⟨⟨[4, 8, 0], none⟩, []⟩

theorem row12_checked :
    checkBadChain row12.initial row12.tail = true := by
  decide +kernel

/-- Saved negative index 926. -/
def row13 : NegativeWitness := ⟨⟨[4, 8, 1], none⟩, []⟩

theorem row13_checked :
    checkBadChain row13.initial row13.tail = true := by
  decide +kernel

/-- Saved negative index 927. -/
def row14 : NegativeWitness := ⟨⟨[4, 8, 2], none⟩, []⟩

theorem row14_checked :
    checkBadChain row14.initial row14.tail = true := by
  decide +kernel

/-- Saved negative index 928. -/
def row15 : NegativeWitness := ⟨⟨[4, 8, 3], none⟩, []⟩

theorem row15_checked :
    checkBadChain row15.initial row15.tail = true := by
  decide +kernel

/-- Saved negative index 929. -/
def row16 : NegativeWitness := ⟨⟨[4, 8, 4], none⟩, []⟩

theorem row16_checked :
    checkBadChain row16.initial row16.tail = true := by
  decide +kernel

/-- Saved negative index 930. -/
def row17 : NegativeWitness := ⟨⟨[4, 8, 5], none⟩, []⟩

theorem row17_checked :
    checkBadChain row17.initial row17.tail = true := by
  decide +kernel

/-- Saved negative index 931. -/
def row18 : NegativeWitness := ⟨⟨[4, 8, 6], none⟩, []⟩

theorem row18_checked :
    checkBadChain row18.initial row18.tail = true := by
  decide +kernel

/-- Saved negative index 932. -/
def row19 : NegativeWitness := ⟨⟨[4, 8, 7], none⟩, []⟩

theorem row19_checked :
    checkBadChain row19.initial row19.tail = true := by
  decide +kernel

/-- Saved negative index 933. -/
def row20 : NegativeWitness := ⟨⟨[4, 8, 8], none⟩, []⟩

theorem row20_checked :
    checkBadChain row20.initial row20.tail = true := by
  decide +kernel

/-- Saved negative index 934. -/
def row21 : NegativeWitness := ⟨⟨[4, 9], some 0⟩, []⟩

theorem row21_checked :
    checkBadChain row21.initial row21.tail = true := by
  decide +kernel

/-- Saved negative index 935. -/
def row22 : NegativeWitness := ⟨⟨[4, 9], some 4⟩, []⟩

theorem row22_checked :
    checkBadChain row22.initial row22.tail = true := by
  decide +kernel

/-- Saved negative index 936. -/
def row23 : NegativeWitness := ⟨⟨[4, 9], some 8⟩, []⟩

theorem row23_checked :
    checkBadChain row23.initial row23.tail = true := by
  decide +kernel

def rows : List NegativeWitness := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23]

def savedWords : List Word := [⟨[4, 7], some 18⟩, ⟨[4, 7], none⟩, ⟨[4, 7, 1], none⟩, ⟨[4, 7, 2], none⟩, ⟨[4, 7, 3], none⟩, ⟨[4, 7, 4], none⟩, ⟨[4, 7, 6], none⟩, ⟨[4, 7, 7], none⟩, ⟨[4, 7, 8], none⟩, ⟨[4, 8], some 4⟩, ⟨[4, 8], some 8⟩, ⟨[4, 8], none⟩, ⟨[4, 8, 0], none⟩, ⟨[4, 8, 1], none⟩, ⟨[4, 8, 2], none⟩, ⟨[4, 8, 3], none⟩, ⟨[4, 8, 4], none⟩, ⟨[4, 8, 5], none⟩, ⟨[4, 8, 6], none⟩, ⟨[4, 8, 7], none⟩, ⟨[4, 8, 8], none⟩, ⟨[4, 9], some 0⟩, ⟨[4, 9], some 4⟩, ⟨[4, 9], some 8⟩]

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
end Agent104.DFASafety.NativeSamples.Negative042
