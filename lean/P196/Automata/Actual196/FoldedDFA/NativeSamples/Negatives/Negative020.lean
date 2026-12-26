import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core
import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.Checks

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Negative020
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved negative index 434. -/
def row00 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨108, by decide⟩

theorem row00_checked :
    checkBadChain row00.initial row00.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨108, by decide⟩

/-- Saved negative index 435. -/
def row01 : NegativeWitness := ⟨⟨[2, 0], some 0⟩, []⟩

theorem row01_checked :
    checkBadChain row01.initial row01.tail = true := by
  decide +kernel

/-- Saved negative index 436. -/
def row02 : NegativeWitness := ⟨⟨[2, 0], some 2⟩, []⟩

theorem row02_checked :
    checkBadChain row02.initial row02.tail = true := by
  decide +kernel

/-- Saved negative index 437. -/
def row03 : NegativeWitness := ⟨⟨[2, 0], some 4⟩, []⟩

theorem row03_checked :
    checkBadChain row03.initial row03.tail = true := by
  decide +kernel

/-- Saved negative index 438. -/
def row04 : NegativeWitness := ⟨⟨[2, 0], some 6⟩, []⟩

theorem row04_checked :
    checkBadChain row04.initial row04.tail = true := by
  decide +kernel

/-- Saved negative index 439. -/
def row05 : NegativeWitness := ⟨⟨[2, 0], some 8⟩, []⟩

theorem row05_checked :
    checkBadChain row05.initial row05.tail = true := by
  decide +kernel

/-- Saved negative index 440. -/
def row06 : NegativeWitness := ⟨⟨[2, 0], some 10⟩, [⟨[4, 1], some 0⟩]⟩

theorem row06_checked :
    checkBadChain row06.initial row06.tail = true := by
  decide +kernel

/-- Saved negative index 441. -/
def row07 : NegativeWitness := ⟨⟨[2, 0], some 14⟩, [⟨[4, 1], some 8⟩]⟩

theorem row07_checked :
    checkBadChain row07.initial row07.tail = true := by
  decide +kernel

/-- Saved negative index 442. -/
def row08 : NegativeWitness := ⟨⟨[2, 0], some 16⟩, [⟨[4, 1], some 12⟩, ⟨[8, 3], some 4⟩]⟩

theorem row08_checked :
    checkBadChain row08.initial row08.tail = true := by
  decide +kernel

/-- Saved negative index 443. -/
def row09 : NegativeWitness := ⟨⟨[2, 0], some 18⟩, [⟨[4, 1], some 16⟩, ⟨[8, 3], some 12⟩, ⟨[16, 7], some 4⟩, ⟨[7, 14, 11], none⟩, ⟨[15, 9, 4], none⟩, ⟨[6, 5, 14], some 8⟩, ⟨[12, 11, 8], some 18⟩, ⟨[3, 5, 10, 17], none⟩, ⟨[6, 11, 1, 16], none⟩, ⟨[13, 2, 4, 13], none⟩, ⟨[4, 6, 6, 8], some 8⟩]⟩

theorem row09_checked :
    checkBadChain row09.initial row09.tail = true := by
  decide +kernel

/-- Saved negative index 444. -/
def row10 : NegativeWitness := ⟨⟨[2, 0], none⟩, []⟩

theorem row10_checked :
    checkBadChain row10.initial row10.tail = true := by
  decide +kernel

/-- Saved negative index 445. -/
def row11 : NegativeWitness := ⟨⟨[2, 0, 0], none⟩, []⟩

theorem row11_checked :
    checkBadChain row11.initial row11.tail = true := by
  decide +kernel

/-- Saved negative index 446. -/
def row12 : NegativeWitness := ⟨⟨[2, 0, 1], none⟩, []⟩

theorem row12_checked :
    checkBadChain row12.initial row12.tail = true := by
  decide +kernel

/-- Saved negative index 447. -/
def row13 : NegativeWitness := ⟨⟨[2, 0, 7], none⟩, []⟩

theorem row13_checked :
    checkBadChain row13.initial row13.tail = true := by
  decide +kernel

/-- Saved negative index 448. -/
def row14 : NegativeWitness := ⟨⟨[2, 1], some 0⟩, []⟩

theorem row14_checked :
    checkBadChain row14.initial row14.tail = true := by
  decide +kernel

/-- Saved negative index 449. -/
def row15 : NegativeWitness := ⟨⟨[2, 1], some 2⟩, []⟩

theorem row15_checked :
    checkBadChain row15.initial row15.tail = true := by
  decide +kernel

/-- Saved negative index 450. -/
def row16 : NegativeWitness := ⟨⟨[2, 1], some 4⟩, []⟩

theorem row16_checked :
    checkBadChain row16.initial row16.tail = true := by
  decide +kernel

/-- Saved negative index 451. -/
def row17 : NegativeWitness := ⟨⟨[2, 1], some 6⟩, []⟩

theorem row17_checked :
    checkBadChain row17.initial row17.tail = true := by
  decide +kernel

/-- Saved negative index 452. -/
def row18 : NegativeWitness := ⟨⟨[2, 1], some 8⟩, []⟩

theorem row18_checked :
    checkBadChain row18.initial row18.tail = true := by
  decide +kernel

/-- Saved negative index 453. -/
def row19 : NegativeWitness := ⟨⟨[2, 1], some 12⟩, [⟨[4, 3], some 4⟩]⟩

theorem row19_checked :
    checkBadChain row19.initial row19.tail = true := by
  decide +kernel

/-- Saved negative index 454. -/
def row20 : NegativeWitness := ⟨⟨[2, 1], some 14⟩, [⟨[4, 3], some 8⟩]⟩

theorem row20_checked :
    checkBadChain row20.initial row20.tail = true := by
  decide +kernel

/-- Saved negative index 455. -/
def row21 : NegativeWitness := ⟨⟨[2, 1], some 16⟩, [⟨[4, 3], some 12⟩, ⟨[8, 7], some 4⟩]⟩

theorem row21_checked :
    checkBadChain row21.initial row21.tail = true := by
  decide +kernel

/-- Saved negative index 456. -/
def row22 : NegativeWitness := ⟨⟨[2, 1], some 18⟩, [⟨[4, 3], some 16⟩, ⟨[8, 7], some 12⟩, ⟨[16, 15], some 4⟩, ⟨[7, 13, 10], none⟩, ⟨[15, 7, 2], none⟩, ⟨[6, 13, 9], some 4⟩, ⟨[13, 6, 9], some 10⟩, ⟨[4, 10, 16, 0], none⟩, ⟨[9, 1, 13, 1], none⟩, ⟨[18, 3, 6, 3], none⟩, ⟨[9, 12, 9, 9], some 6⟩, ⟨[10, 2, 2, 9, 16], none⟩, ⟨[1, 3, 4, 12, 6], some 14⟩, ⟨[2, 6, 9, 4, 14], some 8⟩, ⟨[4, 12, 18, 9, 8], some 18⟩, ⟨[9, 5, 17, 9, 18], some 16⟩, ⟨[18, 11, 15, 0, 18], some 14⟩, ⟨[9, 11, 8, 6, 9, 14], none⟩, ⟨[10, 1, 10, 14, 16, 4], some 10⟩, ⟨[1, 2, 2, 6, 12, 11, 5], none⟩, ⟨[2, 4, 4, 13, 5, 3, 11], none⟩, ⟨[4, 8, 9, 6, 11, 7, 3], none⟩, ⟨[8, 16, 18, 13, 2, 15, 6], none⟩, ⟨[17, 13, 18, 7, 6, 10, 13], none⟩, ⟨[8, 12, 13, 16, 13, 7, 5], some 8⟩, ⟨[17, 5, 8, 14, 7, 15, 10], some 16⟩, ⟨[8, 13, 13, 13, 12, 13, 7, 8], none⟩, ⟨[17, 7, 8, 8, 6, 7, 15, 16], none⟩, ⟨[8, 15, 15, 16, 14, 13, 13, 13], some 14⟩, ⟨[17, 11, 12, 14, 10, 8, 8, 8], some 10⟩, ⟨[8, 10, 5, 8, 6, 9, 16, 16, 9], none⟩, ⟨[17, 0, 11, 16, 13, 9, 13, 14, 0], none⟩, ⟨[8, 8, 2, 9, 11, 4, 4, 9, 5], some 0⟩, ⟨[16, 16, 5, 9, 2, 9, 8, 18, 10], some 0⟩, ⟨[7, 14, 12, 14, 11, 11, 17, 17, 10, 1], none⟩, ⟨[15, 9, 6, 10, 4, 4, 16, 16, 1, 3], none⟩, ⟨[6, 5, 16, 7, 5, 8, 11, 14, 8, 4], some 6⟩, ⟨[12, 11, 12, 15, 10, 17, 3, 9, 17, 8], some 12⟩, ⟨[3, 5, 5, 9, 7, 9, 11, 13, 7, 16, 11], none⟩, ⟨[6, 10, 10, 18, 15, 9, 3, 7, 16, 13, 4], none⟩, ⟨[13, 1, 2, 18, 11, 9, 7, 15, 13, 7, 9], none⟩, ⟨[4, 5, 3, 11, 11, 1, 17, 13, 10, 11, 16], some 18⟩, ⟨[8, 10, 7, 3, 3, 4, 15, 8, 2, 4, 14], some 18⟩, ⟨[17, 0, 15, 6, 6, 9, 10, 17, 4, 9, 9], some 18⟩, ⟨[8, 8, 6, 12, 12, 16, 0, 9, 12, 14, 9, 8], none⟩, ⟨[16, 16, 13, 5, 6, 13, 2, 9, 5, 9, 9, 17], none⟩, ⟨[7, 14, 11, 9, 11, 10, 6, 11, 14, 15, 9, 7], some 16⟩, ⟨[15, 9, 4, 0, 4, 1, 14, 3, 10, 11, 9, 16], some 12⟩, ⟨[6, 5, 14, 4, 4, 5, 6, 8, 4, 3, 2, 7, 10], none⟩, ⟨[12, 11, 8, 9, 8, 10, 12, 16, 8, 6, 4, 15, 1], none⟩, ⟨[3, 5, 10, 17, 17, 9, 4, 10, 15, 14, 10, 10, 7], some 2⟩, ⟨[6, 11, 1, 16, 15, 9, 10, 1, 12, 10, 2, 1, 15], some 4⟩, ⟨[13, 2, 4, 13, 12, 0, 1, 4, 5, 1, 5, 3, 10], some 10⟩, ⟨[4, 6, 6, 8, 7, 3, 1, 5, 9, 6, 6, 8, 4, 2], none⟩]⟩

theorem row22_checked :
    checkBadChain row22.initial row22.tail = true := by
  decide +kernel

def rows : List NegativeWitness := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22]

def savedWords : List Word := [⟨[18], none⟩, ⟨[2, 0], some 0⟩, ⟨[2, 0], some 2⟩, ⟨[2, 0], some 4⟩, ⟨[2, 0], some 6⟩, ⟨[2, 0], some 8⟩, ⟨[2, 0], some 10⟩, ⟨[2, 0], some 14⟩, ⟨[2, 0], some 16⟩, ⟨[2, 0], some 18⟩, ⟨[2, 0], none⟩, ⟨[2, 0, 0], none⟩, ⟨[2, 0, 1], none⟩, ⟨[2, 0, 7], none⟩, ⟨[2, 1], some 0⟩, ⟨[2, 1], some 2⟩, ⟨[2, 1], some 4⟩, ⟨[2, 1], some 6⟩, ⟨[2, 1], some 8⟩, ⟨[2, 1], some 12⟩, ⟨[2, 1], some 14⟩, ⟨[2, 1], some 16⟩, ⟨[2, 1], some 18⟩]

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
end Agent104.DFASafety.NativeSamples.Negative020
