import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core
import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.Checks

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Negative023
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved negative index 504. -/
def row00 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨179, by decide⟩

theorem row00_checked :
    checkBadChain row00.initial row00.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨179, by decide⟩

/-- Saved negative index 505. -/
def row01 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨173, by decide⟩

theorem row01_checked :
    checkBadChain row01.initial row01.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨173, by decide⟩

/-- Saved negative index 506. -/
def row02 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨52, by decide⟩

theorem row02_checked :
    checkBadChain row02.initial row02.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨52, by decide⟩

/-- Saved negative index 507. -/
def row03 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨120, by decide⟩

theorem row03_checked :
    checkBadChain row03.initial row03.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨120, by decide⟩

/-- Saved negative index 508. -/
def row04 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨181, by decide⟩

theorem row04_checked :
    checkBadChain row04.initial row04.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨181, by decide⟩

/-- Saved negative index 509. -/
def row05 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨16, by decide⟩

theorem row05_checked :
    checkBadChain row05.initial row05.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨16, by decide⟩

/-- Saved negative index 510. -/
def row06 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨23, by decide⟩

theorem row06_checked :
    checkBadChain row06.initial row06.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨23, by decide⟩

/-- Saved negative index 511. -/
def row07 : NegativeWitness := ⟨⟨[2, 16], some 0⟩, [⟨[5, 12], some 2⟩, ⟨[11, 4], some 6⟩, ⟨[2, 6, 10], none⟩, ⟨[4, 13, 1], none⟩, ⟨[9, 6, 3], none⟩]⟩

theorem row07_checked :
    checkBadChain row07.initial row07.tail = true := by
  decide +kernel

/-- Saved negative index 512. -/
def row08 : NegativeWitness := ⟨⟨[2, 16], some 2⟩, [⟨[5, 12], some 6⟩, ⟨[11, 4], some 14⟩, ⟨[2, 6, 9], none⟩]⟩

theorem row08_checked :
    checkBadChain row08.initial row08.tail = true := by
  decide +kernel

/-- Saved negative index 513. -/
def row09 : NegativeWitness := ⟨⟨[2, 16], some 6⟩, [⟨[5, 12], some 14⟩, ⟨[11, 5], some 10⟩, ⟨[2, 7, 6], none⟩]⟩

theorem row09_checked :
    checkBadChain row09.initial row09.tail = true := by
  decide +kernel

/-- Saved negative index 514. -/
def row10 : NegativeWitness := ⟨⟨[2, 16], some 12⟩, [⟨[5, 13], some 6⟩, ⟨[11, 6], some 14⟩, ⟨[2, 8, 11], none⟩, ⟨[4, 17, 3], none⟩, ⟨[9, 14, 7], none⟩, ⟨[10, 4, 12], some 14⟩, ⟨[1, 5, 7, 8], none⟩]⟩

theorem row10_checked :
    checkBadChain row10.initial row10.tail = true := by
  decide +kernel

/-- Saved negative index 515. -/
def row11 : NegativeWitness := ⟨⟨[2, 16], none⟩, [⟨[5, 13], none⟩, ⟨[11, 7], none⟩, ⟨[2, 9], some 14⟩, ⟨[5, 9], some 8⟩]⟩

theorem row11_checked :
    checkBadChain row11.initial row11.tail = true := by
  decide +kernel

/-- Saved negative index 516. -/
def row12 : NegativeWitness := ⟨⟨[2, 17], some 0⟩, [⟨[5, 14], some 2⟩, ⟨[11, 8], some 6⟩, ⟨[2, 10, 14], none⟩, ⟨[5, 1, 10], none⟩, ⟨[10, 3, 1], none⟩, ⟨[1, 4, 4], some 2⟩]⟩

theorem row12_checked :
    checkBadChain row12.initial row12.tail = true := by
  decide +kernel

/-- Saved negative index 517. -/
def row13 : NegativeWitness := ⟨⟨[2, 17], some 2⟩, [⟨[5, 14], some 6⟩, ⟨[11, 8], some 14⟩, ⟨[2, 10, 13], none⟩, ⟨[5, 1, 8], none⟩]⟩

theorem row13_checked :
    checkBadChain row13.initial row13.tail = true := by
  decide +kernel

/-- Saved negative index 518. -/
def row14 : NegativeWitness := ⟨⟨[2, 17], some 10⟩, [⟨[5, 15], some 2⟩, ⟨[11, 10], some 6⟩, ⟨[2, 3, 7], none⟩]⟩

theorem row14_checked :
    checkBadChain row14.initial row14.tail = true := by
  decide +kernel

/-- Saved negative index 519. -/
def row15 : NegativeWitness := ⟨⟨[2, 17], none⟩, [⟨[5, 15], none⟩, ⟨[11, 11], none⟩]⟩

theorem row15_checked :
    checkBadChain row15.initial row15.tail = true := by
  decide +kernel

/-- Saved negative index 520. -/
def row16 : NegativeWitness := ⟨⟨[2, 18], some 0⟩, [⟨[5, 16], some 2⟩, ⟨[11, 12], some 6⟩, ⟨[2, 5, 9], none⟩]⟩

theorem row16_checked :
    checkBadChain row16.initial row16.tail = true := by
  decide +kernel

/-- Saved negative index 521. -/
def row17 : NegativeWitness := ⟨⟨[2, 18], none⟩, [⟨[5, 17], none⟩, ⟨[11, 15], none⟩, ⟨[2, 8], some 12⟩, ⟨[4, 17], some 4⟩, ⟨[9, 14], some 10⟩, ⟨[10, 4, 6], none⟩, ⟨[1, 5, 10], some 12⟩, ⟨[2, 11, 1], some 6⟩, ⟨[5, 2, 3], some 12⟩, ⟨[10, 4, 7], some 4⟩, ⟨[1, 5, 11, 11], none⟩, ⟨[2, 11, 3, 4], none⟩, ⟨[5, 2, 7, 8], none⟩]⟩

theorem row17_checked :
    checkBadChain row17.initial row17.tail = true := by
  decide +kernel

/-- Saved negative index 522. -/
def row18 : NegativeWitness := ⟨⟨[2, 2], some 0⟩, []⟩

theorem row18_checked :
    checkBadChain row18.initial row18.tail = true := by
  decide +kernel

/-- Saved negative index 523. -/
def row19 : NegativeWitness := ⟨⟨[2, 2], some 2⟩, []⟩

theorem row19_checked :
    checkBadChain row19.initial row19.tail = true := by
  decide +kernel

/-- Saved negative index 524. -/
def row20 : NegativeWitness := ⟨⟨[2, 2], some 4⟩, []⟩

theorem row20_checked :
    checkBadChain row20.initial row20.tail = true := by
  decide +kernel

/-- Saved negative index 525. -/
def row21 : NegativeWitness := ⟨⟨[2, 2], some 10⟩, [⟨[4, 5], some 0⟩]⟩

theorem row21_checked :
    checkBadChain row21.initial row21.tail = true := by
  decide +kernel

/-- Saved negative index 526. -/
def row22 : NegativeWitness := ⟨⟨[2, 2], some 14⟩, [⟨[4, 5], some 8⟩]⟩

theorem row22_checked :
    checkBadChain row22.initial row22.tail = true := by
  decide +kernel

def rows : List NegativeWitness := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22]

def savedWords : List Word := [⟨[2, 15, 3, 2], some 14⟩, ⟨[2, 15, 3, 2], some 16⟩, ⟨[2, 15, 3, 2, 10], none⟩, ⟨[2, 15, 3, 2, 7], some 18⟩, ⟨[2, 15, 3, 2, 7], none⟩, ⟨[2, 15, 3, 7], none⟩, ⟨[2, 15, 7], some 0⟩, ⟨[2, 16], some 0⟩, ⟨[2, 16], some 2⟩, ⟨[2, 16], some 6⟩, ⟨[2, 16], some 12⟩, ⟨[2, 16], none⟩, ⟨[2, 17], some 0⟩, ⟨[2, 17], some 2⟩, ⟨[2, 17], some 10⟩, ⟨[2, 17], none⟩, ⟨[2, 18], some 0⟩, ⟨[2, 18], none⟩, ⟨[2, 2], some 0⟩, ⟨[2, 2], some 2⟩, ⟨[2, 2], some 4⟩, ⟨[2, 2], some 10⟩, ⟨[2, 2], some 14⟩]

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
end Agent104.DFASafety.NativeSamples.Negative023
