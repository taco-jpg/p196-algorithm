import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core
import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.Checks

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Negative019
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved negative index 417. -/
def row00 : NegativeWitness := ⟨⟨[17], none⟩, [⟨[8], some 16⟩, ⟨[17], some 12⟩, ⟨[8, 11], none⟩, ⟨[17, 3], none⟩, ⟨[8, 11], some 6⟩, ⟨[17, 2], some 14⟩, ⟨[8, 10, 7], none⟩, ⟨[17, 0, 15], none⟩, ⟨[8, 8, 6], some 12⟩, ⟨[16, 16, 13], some 4⟩, ⟨[7, 14, 11, 8], none⟩, ⟨[15, 9, 3, 17], none⟩, ⟨[6, 5, 13, 11], some 16⟩, ⟨[12, 11, 7, 4], some 14⟩, ⟨[3, 5, 9, 11, 9], none⟩, ⟨[6, 11, 9, 3, 0], none⟩, ⟨[13, 2, 9, 7, 0], none⟩, ⟨[4, 6, 11, 16, 7], some 0⟩, ⟨[8, 13, 3, 13, 15], some 0⟩, ⟨[17, 6, 8, 7, 11], some 2⟩, ⟨[8, 14, 14, 15, 9, 4], none⟩, ⟨[17, 9, 10, 11, 9, 9], none⟩, ⟨[8, 8, 1, 3, 2, 0], some 0⟩]⟩

theorem row00_checked :
    checkBadChain row00.initial row00.tail = true := by
  decide +kernel

/-- Saved negative index 418. -/
def row01 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨39, by decide⟩

theorem row01_checked :
    checkBadChain row01.initial row01.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨39, by decide⟩

/-- Saved negative index 419. -/
def row02 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨5, by decide⟩

theorem row02_checked :
    checkBadChain row02.initial row02.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨5, by decide⟩

/-- Saved negative index 420. -/
def row03 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨146, by decide⟩

theorem row03_checked :
    checkBadChain row03.initial row03.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨146, by decide⟩

/-- Saved negative index 421. -/
def row04 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨106, by decide⟩

theorem row04_checked :
    checkBadChain row04.initial row04.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨106, by decide⟩

/-- Saved negative index 422. -/
def row05 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨111, by decide⟩

theorem row05_checked :
    checkBadChain row05.initial row05.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨111, by decide⟩

/-- Saved negative index 423. -/
def row06 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨147, by decide⟩

theorem row06_checked :
    checkBadChain row06.initial row06.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨147, by decide⟩

/-- Saved negative index 424. -/
def row07 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨100, by decide⟩

theorem row07_checked :
    checkBadChain row07.initial row07.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨100, by decide⟩

/-- Saved negative index 425. -/
def row08 : NegativeWitness := ⟨⟨[18], some 2⟩, [⟨[9, 11], none⟩, ⟨[10, 1], some 4⟩, ⟨[1, 2, 5], none⟩]⟩

theorem row08_checked :
    checkBadChain row08.initial row08.tail = true := by
  decide +kernel

/-- Saved negative index 426. -/
def row09 : NegativeWitness := ⟨⟨[18], some 4⟩, [⟨[9, 13], none⟩, ⟨[10, 3], some 8⟩, ⟨[1, 4, 11], none⟩, ⟨[2, 9, 3], none⟩]⟩

theorem row09_checked :
    checkBadChain row09.initial row09.tail = true := by
  decide +kernel

/-- Saved negative index 427. -/
def row10 : NegativeWitness := ⟨⟨[18], some 6⟩, [⟨[9, 15], none⟩, ⟨[10, 5], some 12⟩, ⟨[1, 6, 8], none⟩]⟩

theorem row10_checked :
    checkBadChain row10.initial row10.tail = true := by
  decide +kernel

/-- Saved negative index 428. -/
def row11 : NegativeWitness := ⟨⟨[18], some 8⟩, [⟨[9, 17], none⟩, ⟨[10, 7], some 16⟩, ⟨[1, 8, 14], none⟩, ⟨[2, 17, 9], none⟩, ⟨[5, 15, 0], none⟩, ⟨[11, 10, 1], none⟩, ⟨[2, 3, 2], some 2⟩]⟩

theorem row11_checked :
    checkBadChain row11.initial row11.tail = true := by
  decide +kernel

/-- Saved negative index 429. -/
def row12 : NegativeWitness := ⟨⟨[18], some 10⟩, [⟨[9, 10], none⟩, ⟨[10, 0], some 2⟩, ⟨[1, 1, 2], none⟩]⟩

theorem row12_checked :
    checkBadChain row12.initial row12.tail = true := by
  decide +kernel

/-- Saved negative index 430. -/
def row13 : NegativeWitness := ⟨⟨[18], some 12⟩, [⟨[9, 12], none⟩, ⟨[10, 2], some 6⟩, ⟨[1, 3, 8], none⟩]⟩

theorem row13_checked :
    checkBadChain row13.initial row13.tail = true := by
  decide +kernel

/-- Saved negative index 431. -/
def row14 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨105, by decide⟩

theorem row14_checked :
    checkBadChain row14.initial row14.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨105, by decide⟩

/-- Saved negative index 432. -/
def row15 : NegativeWitness := ⟨⟨[18], some 16⟩, [⟨[9, 16], none⟩, ⟨[10, 6], some 14⟩, ⟨[1, 7, 11], none⟩, ⟨[2, 15, 3], none⟩, ⟨[5, 10, 7], none⟩, ⟨[11, 0, 15], none⟩, ⟨[2, 2, 6], some 12⟩, ⟨[4, 4, 13], some 4⟩, ⟨[8, 9, 6], some 10⟩, ⟨[16, 18, 13], some 0⟩, ⟨[7, 16, 13, 4], none⟩, ⟨[15, 13, 7, 9], none⟩, ⟨[6, 10, 11, 16], some 18⟩, ⟨[13, 1, 4, 14], some 18⟩, ⟨[4, 5, 5, 9, 14], none⟩, ⟨[8, 10, 11, 9, 9], none⟩, ⟨[17, 1, 4, 0, 0], none⟩, ⟨[8, 9, 5, 4, 0], some 0⟩]⟩

theorem row15_checked :
    checkBadChain row15.initial row15.tail = true := by
  decide +kernel

/-- Saved negative index 433. -/
def row16 : NegativeWitness := ⟨⟨[18], some 18⟩, [⟨[9, 18], none⟩, ⟨[10, 8], some 18⟩, ⟨[1, 9, 17], none⟩, ⟨[3, 9, 15], none⟩, ⟨[7, 9, 11], none⟩, ⟨[15, 9, 3], none⟩, ⟨[6, 5, 13], some 6⟩, ⟨[12, 11, 6], some 14⟩, ⟨[3, 5, 8, 11], none⟩, ⟨[6, 10, 17, 3], none⟩, ⟨[13, 1, 15, 7], none⟩, ⟨[4, 5, 7, 13], some 14⟩, ⟨[8, 10, 15, 7], some 10⟩, ⟨[17, 1, 11, 16], some 0⟩, ⟨[8, 9, 3, 9, 7], none⟩]⟩

theorem row16_checked :
    checkBadChain row16.initial row16.tail = true := by
  decide +kernel

def rows : List NegativeWitness := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16]

def savedWords : List Word := [⟨[17], none⟩, ⟨[18, 10], none⟩, ⟨[18, 2], none⟩, ⟨[18, 7], some 14⟩, ⟨[18, 7], none⟩, ⟨[18, 7, 7], some 18⟩, ⟨[18, 7, 7], none⟩, ⟨[18], some 0⟩, ⟨[18], some 2⟩, ⟨[18], some 4⟩, ⟨[18], some 6⟩, ⟨[18], some 8⟩, ⟨[18], some 10⟩, ⟨[18], some 12⟩, ⟨[18], some 14⟩, ⟨[18], some 16⟩, ⟨[18], some 18⟩]

theorem rows_checked :
    ∀ r ∈ rows, checkBadChain r.initial r.tail = true := by
  intro r hr
  change r ∈ [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16] at hr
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
end Agent104.DFASafety.NativeSamples.Negative019
