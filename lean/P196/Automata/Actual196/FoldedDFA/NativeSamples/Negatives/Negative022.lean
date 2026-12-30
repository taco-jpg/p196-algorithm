import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core
import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.Checks

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Negative022
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved negative index 480. -/
def row00 : NegativeWitness := ⟨⟨[2, 12], some 14⟩, [⟨[5, 5], some 10⟩, ⟨[10, 11], some 0⟩, ⟨[1, 3, 2], none⟩]⟩

theorem row00_checked :
    checkBadChain row00.initial row00.tail = true := by
  decide +kernel

/-- Saved negative index 481. -/
def row01 : NegativeWitness := ⟨⟨[2, 12], none⟩, [⟨[5, 5], none⟩]⟩

theorem row01_checked :
    checkBadChain row01.initial row01.tail = true := by
  decide +kernel

/-- Saved negative index 482. -/
def row02 : NegativeWitness := ⟨⟨[2, 13], some 0⟩, [⟨[5, 6], some 2⟩]⟩

theorem row02_checked :
    checkBadChain row02.initial row02.tail = true := by
  decide +kernel

/-- Saved negative index 483. -/
def row03 : NegativeWitness := ⟨⟨[2, 13], some 6⟩, [⟨[5, 6], some 14⟩, ⟨[10, 13], some 8⟩, ⟨[1, 5, 12], none⟩, ⟨[2, 11, 5], none⟩, ⟨[5, 2, 11], none⟩, ⟨[10, 5, 3], none⟩, ⟨[1, 6, 8], some 6⟩]⟩

theorem row03_checked :
    checkBadChain row03.initial row03.tail = true := by
  decide +kernel

/-- Saved negative index 484. -/
def row04 : NegativeWitness := ⟨⟨[2, 13], none⟩, [⟨[5, 7], none⟩]⟩

theorem row04_checked :
    checkBadChain row04.initial row04.tail = true := by
  decide +kernel

/-- Saved negative index 485. -/
def row05 : NegativeWitness := ⟨⟨[2, 14], some 0⟩, [⟨[5, 8], some 2⟩]⟩

theorem row05_checked :
    checkBadChain row05.initial row05.tail = true := by
  decide +kernel

/-- Saved negative index 486. -/
def row06 : NegativeWitness := ⟨⟨[2, 14], some 4⟩, [⟨[5, 8], some 10⟩, ⟨[10, 17], some 0⟩, ⟨[1, 9, 8], none⟩]⟩

theorem row06_checked :
    checkBadChain row06.initial row06.tail = true := by
  decide +kernel

/-- Saved negative index 487. -/
def row07 : NegativeWitness := ⟨⟨[2, 14], some 6⟩, [⟨[5, 8], some 14⟩, ⟨[10, 17], some 8⟩, ⟨[1, 9, 16], none⟩, ⟨[3, 9, 13], none⟩, ⟨[7, 9, 7], none⟩]⟩

theorem row07_checked :
    checkBadChain row07.initial row07.tail = true := by
  decide +kernel

/-- Saved negative index 488. -/
def row08 : NegativeWitness := ⟨⟨[2, 14], some 10⟩, [⟨[5, 9], some 2⟩]⟩

theorem row08_checked :
    checkBadChain row08.initial row08.tail = true := by
  decide +kernel

/-- Saved negative index 489. -/
def row09 : NegativeWitness := ⟨⟨[2, 14], some 12⟩, [⟨[5, 9], some 6⟩]⟩

theorem row09_checked :
    checkBadChain row09.initial row09.tail = true := by
  decide +kernel

/-- Saved negative index 490. -/
def row10 : NegativeWitness := ⟨⟨[2, 14], some 14⟩, [⟨[5, 9], some 10⟩, ⟨[11, 9], some 0⟩, ⟨[2, 1, 10], none⟩, ⟨[4, 3, 1], none⟩]⟩

theorem row10_checked :
    checkBadChain row10.initial row10.tail = true := by
  decide +kernel

/-- Saved negative index 491. -/
def row11 : NegativeWitness := ⟨⟨[2, 14], some 18⟩, [⟨[5, 9], some 18⟩, ⟨[11, 9], some 16⟩, ⟨[2, 2, 7], none⟩]⟩

theorem row11_checked :
    checkBadChain row11.initial row11.tail = true := by
  decide +kernel

/-- Saved negative index 492. -/
def row12 : NegativeWitness := ⟨⟨[2, 14], none⟩, [⟨[5, 9], none⟩]⟩

theorem row12_checked :
    checkBadChain row12.initial row12.tail = true := by
  decide +kernel

/-- Saved negative index 493. -/
def row13 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨26, by decide⟩

theorem row13_checked :
    checkBadChain row13.initial row13.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨26, by decide⟩

/-- Saved negative index 494. -/
def row14 : NegativeWitness := ⟨⟨[2, 15], some 2⟩, [⟨[5, 10], some 6⟩, ⟨[11, 0], some 14⟩, ⟨[2, 2, 5], none⟩]⟩

theorem row14_checked :
    checkBadChain row14.initial row14.tail = true := by
  decide +kernel

/-- Saved negative index 495. -/
def row15 : NegativeWitness := ⟨⟨[2, 15], some 12⟩, [⟨[5, 11], some 6⟩, ⟨[11, 2], some 14⟩, ⟨[2, 4, 7], none⟩]⟩

theorem row15_checked :
    checkBadChain row15.initial row15.tail = true := by
  decide +kernel

/-- Saved negative index 496. -/
def row16 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨32, by decide⟩

theorem row16_checked :
    checkBadChain row16.initial row16.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨32, by decide⟩

/-- Saved negative index 497. -/
def row17 : NegativeWitness := ⟨⟨[2, 15], some 16⟩, [⟨[5, 11], some 14⟩, ⟨[11, 3], some 10⟩, ⟨[2, 5, 4], none⟩]⟩

theorem row17_checked :
    checkBadChain row17.initial row17.tail = true := by
  decide +kernel

/-- Saved negative index 498. -/
def row18 : NegativeWitness := ⟨⟨[2, 15], some 18⟩, [⟨[5, 11], some 18⟩, ⟨[11, 3], some 18⟩, ⟨[2, 5, 12], none⟩, ⟨[4, 11, 5], none⟩, ⟨[9, 2, 11], none⟩, ⟨[18, 5, 3], none⟩, ⟨[9, 14, 8], some 6⟩, ⟨[10, 4, 13, 14], none⟩, ⟨[1, 5, 8, 9], some 10⟩, ⟨[2, 10, 17, 9], some 0⟩, ⟨[5, 1, 15, 9], some 2⟩, ⟨[10, 3, 10, 9], some 6⟩, ⟨[1, 4, 4, 0, 16], none⟩, ⟨[2, 8, 8, 1, 13], none⟩, ⟨[4, 16, 16, 3, 7], none⟩, ⟨[9, 13, 13, 7, 14], none⟩, ⟨[10, 3, 8, 11, 12], some 10⟩, ⟨[1, 4, 11, 10, 5, 4], none⟩, ⟨[2, 9, 3, 1, 11, 8], none⟩, ⟨[4, 18, 6, 3, 2, 17], none⟩, ⟨[9, 16, 13, 6, 5, 15], none⟩, ⟨[10, 6, 11, 10, 11, 11], some 12⟩, ⟨[1, 7, 8, 3, 3, 4, 5], none⟩]⟩

theorem row18_checked :
    checkBadChain row18.initial row18.tail = true := by
  decide +kernel

/-- Saved negative index 499. -/
def row19 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨35, by decide⟩

theorem row19_checked :
    checkBadChain row19.initial row19.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨35, by decide⟩

/-- Saved negative index 500. -/
def row20 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨0, by decide⟩

theorem row20_checked :
    checkBadChain row20.initial row20.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨0, by decide⟩

/-- Saved negative index 501. -/
def row21 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨9, by decide⟩

theorem row21_checked :
    checkBadChain row21.initial row21.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨9, by decide⟩

/-- Saved negative index 502. -/
def row22 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨15, by decide⟩

theorem row22_checked :
    checkBadChain row22.initial row22.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨15, by decide⟩

/-- Saved negative index 503. -/
def row23 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨18, by decide⟩

theorem row23_checked :
    checkBadChain row23.initial row23.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨18, by decide⟩

def rows : List NegativeWitness := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23]

def savedWords : List Word := [⟨[2, 12], some 14⟩, ⟨[2, 12], none⟩, ⟨[2, 13], some 0⟩, ⟨[2, 13], some 6⟩, ⟨[2, 13], none⟩, ⟨[2, 14], some 0⟩, ⟨[2, 14], some 4⟩, ⟨[2, 14], some 6⟩, ⟨[2, 14], some 10⟩, ⟨[2, 14], some 12⟩, ⟨[2, 14], some 14⟩, ⟨[2, 14], some 18⟩, ⟨[2, 14], none⟩, ⟨[2, 15], some 0⟩, ⟨[2, 15], some 2⟩, ⟨[2, 15], some 12⟩, ⟨[2, 15], some 14⟩, ⟨[2, 15], some 16⟩, ⟨[2, 15], some 18⟩, ⟨[2, 15], none⟩, ⟨[2, 15, 2], none⟩, ⟨[2, 15, 3], some 0⟩, ⟨[2, 15, 3], some 14⟩, ⟨[2, 15, 3], none⟩]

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
end Agent104.DFASafety.NativeSamples.Negative022
