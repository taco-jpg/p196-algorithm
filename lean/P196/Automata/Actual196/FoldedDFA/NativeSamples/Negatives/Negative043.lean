import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core
import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.Checks

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Negative043
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved negative index 937. -/
def row00 : NegativeWitness := ⟨⟨[4, 9], some 14⟩, [⟨[9, 9], some 8⟩]⟩

theorem row00_checked :
    checkBadChain row00.initial row00.tail = true := by
  decide +kernel

/-- Saved negative index 938. -/
def row01 : NegativeWitness := ⟨⟨[4, 9], some 16⟩, [⟨[9, 9], some 12⟩, ⟨[10, 9, 2], none⟩, ⟨[1, 0, 12], some 4⟩, ⟨[2, 1, 4], some 10⟩, ⟨[4, 2, 9], some 0⟩]⟩

theorem row01_checked :
    checkBadChain row01.initial row01.tail = true := by
  decide +kernel

/-- Saved negative index 939. -/
def row02 : NegativeWitness := ⟨⟨[4, 9], some 18⟩, [⟨[9, 9], some 16⟩, ⟨[10, 9, 6], none⟩, ⟨[1, 0, 16], some 12⟩, ⟨[2, 1, 13], some 6⟩, ⟨[4, 3, 6], some 14⟩, ⟨[8, 6, 13], some 8⟩, ⟨[16, 13, 6], some 18⟩, ⟨[7, 11, 10, 15], none⟩, ⟨[15, 3, 2, 12], none⟩, ⟨[6, 9, 5, 5], some 6⟩]⟩

theorem row02_checked :
    checkBadChain row02.initial row02.tail = true := by
  decide +kernel

/-- Saved negative index 940. -/
def row03 : NegativeWitness := ⟨⟨[4, 9], none⟩, []⟩

theorem row03_checked :
    checkBadChain row03.initial row03.tail = true := by
  decide +kernel

/-- Saved negative index 941. -/
def row04 : NegativeWitness := ⟨⟨[4, 9, 2], none⟩, []⟩

theorem row04_checked :
    checkBadChain row04.initial row04.tail = true := by
  decide +kernel

/-- Saved negative index 942. -/
def row05 : NegativeWitness := ⟨⟨[4, 9, 7], none⟩, []⟩

theorem row05_checked :
    checkBadChain row05.initial row05.tail = true := by
  decide +kernel

/-- Saved negative index 943. -/
def row06 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨142, by decide⟩

theorem row06_checked :
    checkBadChain row06.initial row06.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨142, by decide⟩

/-- Saved negative index 944. -/
def row07 : NegativeWitness := ⟨⟨[4], some 2⟩, []⟩

theorem row07_checked :
    checkBadChain row07.initial row07.tail = true := by
  decide +kernel

/-- Saved negative index 945. -/
def row08 : NegativeWitness := ⟨⟨[4], some 4⟩, []⟩

theorem row08_checked :
    checkBadChain row08.initial row08.tail = true := by
  decide +kernel

/-- Saved negative index 946. -/
def row09 : NegativeWitness := ⟨⟨[4], some 6⟩, []⟩

theorem row09_checked :
    checkBadChain row09.initial row09.tail = true := by
  decide +kernel

/-- Saved negative index 947. -/
def row10 : NegativeWitness := ⟨⟨[4], some 8⟩, []⟩

theorem row10_checked :
    checkBadChain row10.initial row10.tail = true := by
  decide +kernel

/-- Saved negative index 948. -/
def row11 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨123, by decide⟩

theorem row11_checked :
    checkBadChain row11.initial row11.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨123, by decide⟩

/-- Saved negative index 949. -/
def row12 : NegativeWitness := ⟨⟨[4], some 12⟩, [⟨[9], some 4⟩]⟩

theorem row12_checked :
    checkBadChain row12.initial row12.tail = true := by
  decide +kernel

/-- Saved negative index 950. -/
def row13 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨153, by decide⟩

theorem row13_checked :
    checkBadChain row13.initial row13.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨153, by decide⟩

/-- Saved negative index 951. -/
def row14 : NegativeWitness := ⟨⟨[4], some 16⟩, [⟨[9], some 12⟩, ⟨[10, 2], none⟩, ⟨[1, 3], some 4⟩]⟩

theorem row14_checked :
    checkBadChain row14.initial row14.tail = true := by
  decide +kernel

/-- Saved negative index 952. -/
def row15 : NegativeWitness := ⟨⟨[4], some 18⟩, [⟨[9], some 16⟩, ⟨[10, 6], none⟩, ⟨[1, 7], some 12⟩, ⟨[2, 15], some 4⟩, ⟨[5, 10], some 10⟩, ⟨[11, 1], some 2⟩, ⟨[2, 3, 3], none⟩]⟩

theorem row15_checked :
    checkBadChain row15.initial row15.tail = true := by
  decide +kernel

/-- Saved negative index 953. -/
def row16 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨156, by decide⟩

theorem row16_checked :
    checkBadChain row16.initial row16.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨156, by decide⟩

/-- Saved negative index 954. -/
def row17 : NegativeWitness := ⟨⟨[5, 0], some 2⟩, []⟩

theorem row17_checked :
    checkBadChain row17.initial row17.tail = true := by
  decide +kernel

/-- Saved negative index 955. -/
def row18 : NegativeWitness := ⟨⟨[5, 0], some 6⟩, []⟩

theorem row18_checked :
    checkBadChain row18.initial row18.tail = true := by
  decide +kernel

/-- Saved negative index 956. -/
def row19 : NegativeWitness := ⟨⟨[5, 0], some 12⟩, [⟨[10, 1], some 4⟩, ⟨[1, 2, 5], none⟩]⟩

theorem row19_checked :
    checkBadChain row19.initial row19.tail = true := by
  decide +kernel

/-- Saved negative index 957. -/
def row20 : NegativeWitness := ⟨⟨[5, 0], some 16⟩, [⟨[10, 1], some 12⟩, ⟨[1, 2, 4], none⟩]⟩

theorem row20_checked :
    checkBadChain row20.initial row20.tail = true := by
  decide +kernel

/-- Saved negative index 958. -/
def row21 : NegativeWitness := ⟨⟨[5, 0], some 18⟩, [⟨[10, 1], some 16⟩, ⟨[1, 2, 8], none⟩]⟩

theorem row21_checked :
    checkBadChain row21.initial row21.tail = true := by
  decide +kernel

/-- Saved negative index 959. -/
def row22 : NegativeWitness := ⟨⟨[5, 0], none⟩, []⟩

theorem row22_checked :
    checkBadChain row22.initial row22.tail = true := by
  decide +kernel

/-- Saved negative index 960. -/
def row23 : NegativeWitness := ⟨⟨[5, 0, 7], none⟩, []⟩

theorem row23_checked :
    checkBadChain row23.initial row23.tail = true := by
  decide +kernel

def rows : List NegativeWitness := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23]

def savedWords : List Word := [⟨[4, 9], some 14⟩, ⟨[4, 9], some 16⟩, ⟨[4, 9], some 18⟩, ⟨[4, 9], none⟩, ⟨[4, 9, 2], none⟩, ⟨[4, 9, 7], none⟩, ⟨[4], some 0⟩, ⟨[4], some 2⟩, ⟨[4], some 4⟩, ⟨[4], some 6⟩, ⟨[4], some 8⟩, ⟨[4], some 10⟩, ⟨[4], some 12⟩, ⟨[4], some 14⟩, ⟨[4], some 16⟩, ⟨[4], some 18⟩, ⟨[4], none⟩, ⟨[5, 0], some 2⟩, ⟨[5, 0], some 6⟩, ⟨[5, 0], some 12⟩, ⟨[5, 0], some 16⟩, ⟨[5, 0], some 18⟩, ⟨[5, 0], none⟩, ⟨[5, 0, 7], none⟩]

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
end Agent104.DFASafety.NativeSamples.Negative043
