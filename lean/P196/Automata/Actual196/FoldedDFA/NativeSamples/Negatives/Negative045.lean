import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core
import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.Checks

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Negative045
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved negative index 985. -/
def row00 : NegativeWitness := ⟨⟨[5, 12], some 0⟩, [⟨[11, 4], some 2⟩, ⟨[2, 6, 6], none⟩]⟩

theorem row00_checked :
    checkBadChain row00.initial row00.tail = true := by
  decide +kernel

/-- Saved negative index 986. -/
def row01 : NegativeWitness := ⟨⟨[5, 12], some 2⟩, [⟨[11, 4], some 6⟩, ⟨[2, 6, 10], none⟩, ⟨[4, 13, 1], none⟩, ⟨[9, 6, 3], none⟩]⟩

theorem row01_checked :
    checkBadChain row01.initial row01.tail = true := by
  decide +kernel

/-- Saved negative index 987. -/
def row02 : NegativeWitness := ⟨⟨[5, 12], some 6⟩, [⟨[11, 4], some 14⟩, ⟨[2, 6, 9], none⟩]⟩

theorem row02_checked :
    checkBadChain row02.initial row02.tail = true := by
  decide +kernel

/-- Saved negative index 988. -/
def row03 : NegativeWitness := ⟨⟨[5, 12], none⟩, [⟨[11, 5], none⟩, ⟨[2, 7], some 10⟩, ⟨[4, 15], some 0⟩, ⟨[9, 10], some 2⟩, ⟨[10, 0, 3], none⟩, ⟨[1, 1, 3], some 6⟩]⟩

theorem row03_checked :
    checkBadChain row03.initial row03.tail = true := by
  decide +kernel

/-- Saved negative index 989. -/
def row04 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨162, by decide⟩

theorem row04_checked :
    checkBadChain row04.initial row04.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨162, by decide⟩

/-- Saved negative index 990. -/
def row05 : NegativeWitness := ⟨⟨[5, 14], some 2⟩, [⟨[11, 8], some 6⟩, ⟨[2, 10, 14], none⟩, ⟨[5, 1, 10], none⟩, ⟨[10, 3, 1], none⟩, ⟨[1, 4, 4], some 2⟩]⟩

theorem row05_checked :
    checkBadChain row05.initial row05.tail = true := by
  decide +kernel

/-- Saved negative index 991. -/
def row06 : NegativeWitness := ⟨⟨[5, 14], some 6⟩, [⟨[11, 8], some 14⟩, ⟨[2, 10, 13], none⟩, ⟨[5, 1, 8], none⟩]⟩

theorem row06_checked :
    checkBadChain row06.initial row06.tail = true := by
  decide +kernel

/-- Saved negative index 992. -/
def row07 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨82, by decide⟩

theorem row07_checked :
    checkBadChain row07.initial row07.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨82, by decide⟩

/-- Saved negative index 993. -/
def row08 : NegativeWitness := ⟨⟨[5, 14], some 16⟩, [⟨[11, 9], some 14⟩, ⟨[2, 2, 5], none⟩]⟩

theorem row08_checked :
    checkBadChain row08.initial row08.tail = true := by
  decide +kernel

/-- Saved negative index 994. -/
def row09 : NegativeWitness := ⟨⟨[5, 14], none⟩, [⟨[11, 9], none⟩, ⟨[2, 2], some 0⟩]⟩

theorem row09_checked :
    checkBadChain row09.initial row09.tail = true := by
  decide +kernel

/-- Saved negative index 995. -/
def row10 : NegativeWitness := ⟨⟨[5, 15], some 0⟩, [⟨[11, 10], some 2⟩, ⟨[2, 3, 3], none⟩]⟩

theorem row10_checked :
    checkBadChain row10.initial row10.tail = true := by
  decide +kernel

/-- Saved negative index 996. -/
def row11 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨119, by decide⟩

theorem row11_checked :
    checkBadChain row11.initial row11.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨119, by decide⟩

/-- Saved negative index 997. -/
def row12 : NegativeWitness := ⟨⟨[5, 16], some 16⟩, [⟨[11, 13], some 14⟩, ⟨[2, 6, 9], none⟩]⟩

theorem row12_checked :
    checkBadChain row12.initial row12.tail = true := by
  decide +kernel

/-- Saved negative index 998. -/
def row13 : NegativeWitness := ⟨⟨[5, 16], none⟩, [⟨[11, 13], none⟩, ⟨[2, 6], some 8⟩]⟩

theorem row13_checked :
    checkBadChain row13.initial row13.tail = true := by
  decide +kernel

/-- Saved negative index 999. -/
def row14 : NegativeWitness := ⟨⟨[5, 17], some 6⟩, [⟨[11, 14], some 14⟩, ⟨[2, 7, 10], none⟩, ⟨[4, 15, 1], none⟩, ⟨[9, 10, 3], none⟩, ⟨[10, 0, 4], some 6⟩, ⟨[1, 1, 4, 10], none⟩, ⟨[2, 2, 9, 1], none⟩]⟩

theorem row14_checked :
    checkBadChain row14.initial row14.tail = true := by
  decide +kernel

/-- Saved negative index 1000. -/
def row15 : NegativeWitness := ⟨⟨[5, 17], some 10⟩, [⟨[11, 15], some 2⟩, ⟨[2, 8, 8], none⟩]⟩

theorem row15_checked :
    checkBadChain row15.initial row15.tail = true := by
  decide +kernel

/-- Saved negative index 1001. -/
def row16 : NegativeWitness := ⟨⟨[5, 18], some 10⟩, [⟨[11, 17], some 2⟩, ⟨[2, 10, 10], none⟩, ⟨[5, 1, 2], none⟩]⟩

theorem row16_checked :
    checkBadChain row16.initial row16.tail = true := by
  decide +kernel

/-- Saved negative index 1002. -/
def row17 : NegativeWitness := ⟨⟨[5, 18], some 14⟩, [⟨[11, 17], some 10⟩, ⟨[2, 10, 9], none⟩, ⟨[5, 1, 0], none⟩]⟩

theorem row17_checked :
    checkBadChain row17.initial row17.tail = true := by
  decide +kernel

/-- Saved negative index 1003. -/
def row18 : NegativeWitness := ⟨⟨[5, 2], some 2⟩, []⟩

theorem row18_checked :
    checkBadChain row18.initial row18.tail = true := by
  decide +kernel

/-- Saved negative index 1004. -/
def row19 : NegativeWitness := ⟨⟨[5, 2], some 6⟩, []⟩

theorem row19_checked :
    checkBadChain row19.initial row19.tail = true := by
  decide +kernel

/-- Saved negative index 1005. -/
def row20 : NegativeWitness := ⟨⟨[5, 2], some 10⟩, [⟨[10, 5], some 0⟩, ⟨[1, 6, 5], none⟩]⟩

theorem row20_checked :
    checkBadChain row20.initial row20.tail = true := by
  decide +kernel

/-- Saved negative index 1006. -/
def row21 : NegativeWitness := ⟨⟨[5, 2], some 16⟩, [⟨[10, 5], some 12⟩, ⟨[1, 6, 8], none⟩]⟩

theorem row21_checked :
    checkBadChain row21.initial row21.tail = true := by
  decide +kernel

/-- Saved negative index 1007. -/
def row22 : NegativeWitness := ⟨⟨[5, 2], some 18⟩, [⟨[10, 5], some 16⟩, ⟨[1, 6, 12], none⟩, ⟨[2, 13, 5], none⟩, ⟨[5, 6, 11], none⟩, ⟨[10, 13, 3], none⟩, ⟨[1, 5, 7], some 6⟩]⟩

theorem row22_checked :
    checkBadChain row22.initial row22.tail = true := by
  decide +kernel

/-- Saved negative index 1008. -/
def row23 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨17, by decide⟩

theorem row23_checked :
    checkBadChain row23.initial row23.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨17, by decide⟩

def rows : List NegativeWitness := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23]

def savedWords : List Word := [⟨[5, 12], some 0⟩, ⟨[5, 12], some 2⟩, ⟨[5, 12], some 6⟩, ⟨[5, 12], none⟩, ⟨[5, 13], none⟩, ⟨[5, 14], some 2⟩, ⟨[5, 14], some 6⟩, ⟨[5, 14], some 14⟩, ⟨[5, 14], some 16⟩, ⟨[5, 14], none⟩, ⟨[5, 15], some 0⟩, ⟨[5, 15], some 16⟩, ⟨[5, 16], some 16⟩, ⟨[5, 16], none⟩, ⟨[5, 17], some 6⟩, ⟨[5, 17], some 10⟩, ⟨[5, 18], some 10⟩, ⟨[5, 18], some 14⟩, ⟨[5, 2], some 2⟩, ⟨[5, 2], some 6⟩, ⟨[5, 2], some 10⟩, ⟨[5, 2], some 16⟩, ⟨[5, 2], some 18⟩, ⟨[5, 2], none⟩]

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
end Agent104.DFASafety.NativeSamples.Negative045
