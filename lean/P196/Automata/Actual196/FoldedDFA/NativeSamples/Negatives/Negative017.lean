import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core
import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.Checks

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Negative017
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved negative index 382. -/
def row00 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨63, by decide⟩

theorem row00_checked :
    checkBadChain row00.initial row00.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨63, by decide⟩

/-- Saved negative index 383. -/
def row01 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨78, by decide⟩

theorem row01_checked :
    checkBadChain row01.initial row01.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨78, by decide⟩

/-- Saved negative index 384. -/
def row02 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨13, by decide⟩

theorem row02_checked :
    checkBadChain row02.initial row02.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨13, by decide⟩

/-- Saved negative index 385. -/
def row03 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨136, by decide⟩

theorem row03_checked :
    checkBadChain row03.initial row03.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨136, by decide⟩

/-- Saved negative index 386. -/
def row04 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨30, by decide⟩

theorem row04_checked :
    checkBadChain row04.initial row04.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨30, by decide⟩

/-- Saved negative index 387. -/
def row05 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨104, by decide⟩

theorem row05_checked :
    checkBadChain row05.initial row05.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨104, by decide⟩

/-- Saved negative index 388. -/
def row06 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨144, by decide⟩

theorem row06_checked :
    checkBadChain row06.initial row06.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨144, by decide⟩

/-- Saved negative index 389. -/
def row07 : NegativeWitness := ⟨⟨[15], some 2⟩, [⟨[6, 8], none⟩]⟩

theorem row07_checked :
    checkBadChain row07.initial row07.tail = true := by
  decide +kernel

/-- Saved negative index 390. -/
def row08 : NegativeWitness := ⟨⟨[15], some 4⟩, [⟨[6, 10], none⟩, ⟨[13, 1], none⟩, ⟨[4, 5], some 2⟩]⟩

theorem row08_checked :
    checkBadChain row08.initial row08.tail = true := by
  decide +kernel

/-- Saved negative index 391. -/
def row09 : NegativeWitness := ⟨⟨[15], some 6⟩, [⟨[6, 12], none⟩, ⟨[13, 5], none⟩, ⟨[4, 9], some 10⟩, ⟨[9, 9], some 0⟩]⟩

theorem row09_checked :
    checkBadChain row09.initial row09.tail = true := by
  decide +kernel

/-- Saved negative index 392. -/
def row10 : NegativeWitness := ⟨⟨[15], some 8⟩, [⟨[6, 14], none⟩, ⟨[13, 9], none⟩, ⟨[4, 4], some 0⟩]⟩

theorem row10_checked :
    checkBadChain row10.initial row10.tail = true := by
  decide +kernel

/-- Saved negative index 393. -/
def row11 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨126, by decide⟩

theorem row11_checked :
    checkBadChain row11.initial row11.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨126, by decide⟩

/-- Saved negative index 394. -/
def row12 : NegativeWitness := ⟨⟨[15], some 12⟩, [⟨[6, 9], none⟩]⟩

theorem row12_checked :
    checkBadChain row12.initial row12.tail = true := by
  decide +kernel

/-- Saved negative index 395. -/
def row13 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨170, by decide⟩

theorem row13_checked :
    checkBadChain row13.initial row13.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨170, by decide⟩

/-- Saved negative index 396. -/
def row14 : NegativeWitness := ⟨⟨[15], some 18⟩, [⟨[6, 15], none⟩, ⟨[13, 11], none⟩, ⟨[4, 6], some 4⟩]⟩

theorem row14_checked :
    checkBadChain row14.initial row14.tail = true := by
  decide +kernel

/-- Saved negative index 397. -/
def row15 : NegativeWitness := ⟨⟨[15], none⟩, [⟨[6], some 12⟩, ⟨[13], some 4⟩, ⟨[4, 8], none⟩]⟩

theorem row15_checked :
    checkBadChain row15.initial row15.tail = true := by
  decide +kernel

/-- Saved negative index 398. -/
def row16 : NegativeWitness := ⟨⟨[16], some 0⟩, [⟨[7, 7], none⟩]⟩

theorem row16_checked :
    checkBadChain row16.initial row16.tail = true := by
  decide +kernel

/-- Saved negative index 399. -/
def row17 : NegativeWitness := ⟨⟨[16], some 2⟩, [⟨[7, 9], none⟩]⟩

theorem row17_checked :
    checkBadChain row17.initial row17.tail = true := by
  decide +kernel

/-- Saved negative index 400. -/
def row18 : NegativeWitness := ⟨⟨[16], some 4⟩, [⟨[7, 11], none⟩, ⟨[15, 3], none⟩, ⟨[6, 9], some 6⟩]⟩

theorem row18_checked :
    checkBadChain row18.initial row18.tail = true := by
  decide +kernel

/-- Saved negative index 401. -/
def row19 : NegativeWitness := ⟨⟨[16], some 6⟩, [⟨[7, 13], none⟩, ⟨[15, 7], none⟩, ⟨[6, 13], some 14⟩, ⟨[13, 7], some 10⟩, ⟨[4, 11, 8], none⟩, ⟨[9, 2, 17], none⟩, ⟨[18, 5, 15], none⟩, ⟨[9, 14, 11], some 12⟩, ⟨[10, 4, 7, 5], none⟩, ⟨[1, 5, 11, 12], some 10⟩, ⟨[2, 11, 3, 6], some 2⟩, ⟨[5, 2, 7, 12], some 4⟩, ⟨[10, 4, 15, 4], some 10⟩, ⟨[1, 5, 10, 10, 5], none⟩, ⟨[2, 11, 1, 1, 11], none⟩, ⟨[5, 2, 3, 3, 3], none⟩]⟩

theorem row19_checked :
    checkBadChain row19.initial row19.tail = true := by
  decide +kernel

/-- Saved negative index 402. -/
def row20 : NegativeWitness := ⟨⟨[16], some 8⟩, [⟨[7, 15], none⟩, ⟨[15, 11], none⟩, ⟨[6, 8], some 4⟩]⟩

theorem row20_checked :
    checkBadChain row20.initial row20.tail = true := by
  decide +kernel

/-- Saved negative index 403. -/
def row21 : NegativeWitness := ⟨⟨[16], some 10⟩, [⟨[7, 8], none⟩]⟩

theorem row21_checked :
    checkBadChain row21.initial row21.tail = true := by
  decide +kernel

/-- Saved negative index 404. -/
def row22 : NegativeWitness := ⟨⟨[16], some 12⟩, [⟨[7, 10], none⟩, ⟨[15, 1], none⟩, ⟨[6, 7], some 2⟩]⟩

theorem row22_checked :
    checkBadChain row22.initial row22.tail = true := by
  decide +kernel

/-- Saved negative index 405. -/
def row23 : NegativeWitness := ⟨⟨[16], some 14⟩, [⟨[7, 12], none⟩, ⟨[15, 5], none⟩, ⟨[6, 11], some 10⟩, ⟨[13, 3], some 2⟩, ⟨[4, 7, 5], none⟩]⟩

theorem row23_checked :
    checkBadChain row23.initial row23.tail = true := by
  decide +kernel

def rows : List NegativeWitness := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23]

def savedWords : List Word := [⟨[15, 11, 10], none⟩, ⟨[15, 14], some 14⟩, ⟨[15, 2], none⟩, ⟨[15, 3], some 10⟩, ⟨[15, 3, 2], none⟩, ⟨[15, 7], some 0⟩, ⟨[15], some 0⟩, ⟨[15], some 2⟩, ⟨[15], some 4⟩, ⟨[15], some 6⟩, ⟨[15], some 8⟩, ⟨[15], some 10⟩, ⟨[15], some 12⟩, ⟨[15], some 14⟩, ⟨[15], some 18⟩, ⟨[15], none⟩, ⟨[16], some 0⟩, ⟨[16], some 2⟩, ⟨[16], some 4⟩, ⟨[16], some 6⟩, ⟨[16], some 8⟩, ⟨[16], some 10⟩, ⟨[16], some 12⟩, ⟨[16], some 14⟩]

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
end Agent104.DFASafety.NativeSamples.Negative017
