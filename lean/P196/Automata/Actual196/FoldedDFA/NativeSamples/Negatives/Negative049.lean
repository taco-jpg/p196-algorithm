import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core
import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.Checks

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Negative049
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved negative index 1081. -/
def row00 : NegativeWitness := ⟨⟨[6, 0], none⟩, []⟩

theorem row00_checked :
    checkBadChain row00.initial row00.tail = true := by
  decide +kernel

/-- Saved negative index 1082. -/
def row01 : NegativeWitness := ⟨⟨[6, 0, 0], none⟩, []⟩

theorem row01_checked :
    checkBadChain row01.initial row01.tail = true := by
  decide +kernel

/-- Saved negative index 1083. -/
def row02 : NegativeWitness := ⟨⟨[6, 0, 2], none⟩, []⟩

theorem row02_checked :
    checkBadChain row02.initial row02.tail = true := by
  decide +kernel

/-- Saved negative index 1084. -/
def row03 : NegativeWitness := ⟨⟨[6, 0, 3], none⟩, []⟩

theorem row03_checked :
    checkBadChain row03.initial row03.tail = true := by
  decide +kernel

/-- Saved negative index 1085. -/
def row04 : NegativeWitness := ⟨⟨[6, 0, 6], none⟩, []⟩

theorem row04_checked :
    checkBadChain row04.initial row04.tail = true := by
  decide +kernel

/-- Saved negative index 1086. -/
def row05 : NegativeWitness := ⟨⟨[6, 0, 7], none⟩, []⟩

theorem row05_checked :
    checkBadChain row05.initial row05.tail = true := by
  decide +kernel

/-- Saved negative index 1087. -/
def row06 : NegativeWitness := ⟨⟨[6, 0, 8], none⟩, []⟩

theorem row06_checked :
    checkBadChain row06.initial row06.tail = true := by
  decide +kernel

/-- Saved negative index 1088. -/
def row07 : NegativeWitness := ⟨⟨[6, 1], some 2⟩, []⟩

theorem row07_checked :
    checkBadChain row07.initial row07.tail = true := by
  decide +kernel

/-- Saved negative index 1089. -/
def row08 : NegativeWitness := ⟨⟨[6, 1], some 18⟩, [⟨[12, 3], some 16⟩, ⟨[3, 6, 10], none⟩, ⟨[6, 13, 1], none⟩, ⟨[13, 6, 3], none⟩, ⟨[4, 10, 9], some 6⟩, ⟨[9, 0, 9], some 14⟩, ⟨[18, 1, 9], some 8⟩, ⟨[9, 10, 10, 17], none⟩, ⟨[10, 0, 2, 9], some 16⟩, ⟨[1, 1, 2, 12, 6], none⟩, ⟨[2, 2, 5, 4, 13], none⟩, ⟨[4, 4, 10, 9, 7], none⟩, ⟨[8, 9, 0, 9, 15], none⟩, ⟨[16, 18, 1, 9, 11], none⟩, ⟨[7, 16, 10, 11, 1], some 4⟩, ⟨[15, 13, 2, 3, 3], some 8⟩, ⟨[6, 10, 6, 5, 6, 11], none⟩, ⟨[13, 0, 13, 10, 13, 3], none⟩, ⟨[4, 4, 4, 5, 5, 7], some 6⟩]⟩

theorem row08_checked :
    checkBadChain row08.initial row08.tail = true := by
  decide +kernel

/-- Saved negative index 1090. -/
def row09 : NegativeWitness := ⟨⟨[6, 1], none⟩, []⟩

theorem row09_checked :
    checkBadChain row09.initial row09.tail = true := by
  decide +kernel

/-- Saved negative index 1091. -/
def row10 : NegativeWitness := ⟨⟨[6, 1, 1], none⟩, []⟩

theorem row10_checked :
    checkBadChain row10.initial row10.tail = true := by
  decide +kernel

/-- Saved negative index 1092. -/
def row11 : NegativeWitness := ⟨⟨[6, 1, 7], none⟩, []⟩

theorem row11_checked :
    checkBadChain row11.initial row11.tail = true := by
  decide +kernel

/-- Saved negative index 1093. -/
def row12 : NegativeWitness := ⟨⟨[6, 10], some 2⟩, [⟨[13, 0], some 6⟩, ⟨[4, 4, 6], none⟩]⟩

theorem row12_checked :
    checkBadChain row12.initial row12.tail = true := by
  decide +kernel

/-- Saved negative index 1094. -/
def row13 : NegativeWitness := ⟨⟨[6, 10], some 16⟩, [⟨[13, 1], some 14⟩, ⟨[4, 5, 6], none⟩]⟩

theorem row13_checked :
    checkBadChain row13.initial row13.tail = true := by
  decide +kernel

/-- Saved negative index 1095. -/
def row14 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨45, by decide⟩

theorem row14_checked :
    checkBadChain row14.initial row14.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨45, by decide⟩

/-- Saved negative index 1096. -/
def row15 : NegativeWitness := ⟨⟨[6, 11], some 0⟩, [⟨[13, 2], some 2⟩, ⟨[4, 6, 4], none⟩]⟩

theorem row15_checked :
    checkBadChain row15.initial row15.tail = true := by
  decide +kernel

/-- Saved negative index 1097. -/
def row16 : NegativeWitness := ⟨⟨[6, 11], some 4⟩, [⟨[13, 2], some 10⟩, ⟨[4, 6, 3], none⟩]⟩

theorem row16_checked :
    checkBadChain row16.initial row16.tail = true := by
  decide +kernel

/-- Saved negative index 1098. -/
def row17 : NegativeWitness := ⟨⟨[6, 11], some 6⟩, [⟨[13, 2], some 14⟩, ⟨[4, 6, 7], none⟩]⟩

theorem row17_checked :
    checkBadChain row17.initial row17.tail = true := by
  decide +kernel

/-- Saved negative index 1099. -/
def row18 : NegativeWitness := ⟨⟨[6, 11], some 8⟩, [⟨[13, 2], some 18⟩, ⟨[4, 6, 11], none⟩, ⟨[8, 13, 3], none⟩, ⟨[17, 6, 7], none⟩, ⟨[8, 14, 13], some 14⟩, ⟨[17, 9, 8], some 10⟩, ⟨[8, 7, 18, 9], none⟩, ⟨[16, 15, 17, 0], none⟩, ⟨[7, 13, 14, 8], some 0⟩, ⟨[15, 7, 9, 17], some 0⟩, ⟨[6, 13, 17, 7, 8], none⟩, ⟨[13, 7, 15, 15, 16], none⟩, ⟨[4, 11, 13, 12, 13], some 14⟩, ⟨[9, 3, 8, 6, 8], some 10⟩, ⟨[18, 6, 16, 12, 17], some 0⟩, ⟨[9, 15, 13, 10, 11, 8], none⟩, ⟨[10, 5, 10, 5, 3, 10], some 16⟩, ⟨[1, 6, 6, 6, 8, 4, 8], none⟩]⟩

theorem row18_checked :
    checkBadChain row18.initial row18.tail = true := by
  decide +kernel

/-- Saved negative index 1100. -/
def row19 : NegativeWitness := ⟨⟨[6, 11], some 10⟩, [⟨[13, 3], some 2⟩, ⟨[4, 7, 5], none⟩]⟩

theorem row19_checked :
    checkBadChain row19.initial row19.tail = true := by
  decide +kernel

/-- Saved negative index 1101. -/
def row20 : NegativeWitness := ⟨⟨[6, 11], some 12⟩, [⟨[13, 3], some 6⟩, ⟨[4, 7, 9], none⟩]⟩

theorem row20_checked :
    checkBadChain row20.initial row20.tail = true := by
  decide +kernel

/-- Saved negative index 1102. -/
def row21 : NegativeWitness := ⟨⟨[6, 11], some 14⟩, [⟨[13, 3], some 10⟩, ⟨[4, 7, 4], none⟩]⟩

theorem row21_checked :
    checkBadChain row21.initial row21.tail = true := by
  decide +kernel

/-- Saved negative index 1103. -/
def row22 : NegativeWitness := ⟨⟨[6, 11], some 18⟩, [⟨[13, 3], some 18⟩, ⟨[4, 7, 12], none⟩, ⟨[8, 15, 5], none⟩, ⟨[17, 10, 11], none⟩, ⟨[8, 9, 3], some 4⟩]⟩

theorem row22_checked :
    checkBadChain row22.initial row22.tail = true := by
  decide +kernel

/-- Saved negative index 1104. -/
def row23 : NegativeWitness := ⟨⟨[6, 11], none⟩, [⟨[13, 3], none⟩, ⟨[4, 7], some 6⟩]⟩

theorem row23_checked :
    checkBadChain row23.initial row23.tail = true := by
  decide +kernel

def rows : List NegativeWitness := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23]

def savedWords : List Word := [⟨[6, 0], none⟩, ⟨[6, 0, 0], none⟩, ⟨[6, 0, 2], none⟩, ⟨[6, 0, 3], none⟩, ⟨[6, 0, 6], none⟩, ⟨[6, 0, 7], none⟩, ⟨[6, 0, 8], none⟩, ⟨[6, 1], some 2⟩, ⟨[6, 1], some 18⟩, ⟨[6, 1], none⟩, ⟨[6, 1, 1], none⟩, ⟨[6, 1, 7], none⟩, ⟨[6, 10], some 2⟩, ⟨[6, 10], some 16⟩, ⟨[6, 10], none⟩, ⟨[6, 11], some 0⟩, ⟨[6, 11], some 4⟩, ⟨[6, 11], some 6⟩, ⟨[6, 11], some 8⟩, ⟨[6, 11], some 10⟩, ⟨[6, 11], some 12⟩, ⟨[6, 11], some 14⟩, ⟨[6, 11], some 18⟩, ⟨[6, 11], none⟩]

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
end Agent104.DFASafety.NativeSamples.Negative049
