import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core
import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.Checks

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Negative065
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved negative index 1414. -/
def row00 : NegativeWitness := ⟨⟨[9, 12], none⟩, [⟨[10, 2], some 6⟩, ⟨[1, 3, 8], none⟩]⟩

theorem row00_checked :
    checkBadChain row00.initial row00.tail = true := by
  decide +kernel

/-- Saved negative index 1415. -/
def row01 : NegativeWitness := ⟨⟨[9, 13], some 0⟩, [⟨[10, 3, 4], none⟩, ⟨[1, 4, 7], some 8⟩]⟩

theorem row01_checked :
    checkBadChain row01.initial row01.tail = true := by
  decide +kernel

/-- Saved negative index 1416. -/
def row02 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨134, by decide⟩

theorem row02_checked :
    checkBadChain row02.initial row02.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨134, by decide⟩

/-- Saved negative index 1417. -/
def row03 : NegativeWitness := ⟨⟨[9, 14], some 0⟩, [⟨[10, 4, 5], none⟩, ⟨[1, 5, 9], some 10⟩, ⟨[2, 11, 9], some 0⟩, ⟨[5, 2, 9], some 2⟩]⟩

theorem row03_checked :
    checkBadChain row03.initial row03.tail = true := by
  decide +kernel

/-- Saved negative index 1418. -/
def row04 : NegativeWitness := ⟨⟨[9, 15], some 2⟩, [⟨[10, 5, 8], none⟩, ⟨[1, 6, 13], some 16⟩, ⟨[2, 13, 7], some 14⟩, ⟨[5, 6, 16], some 8⟩, ⟨[10, 13, 12], some 18⟩, ⟨[1, 5, 7, 12], none⟩, ⟨[2, 10, 15, 5], none⟩, ⟨[5, 1, 11, 11], none⟩, ⟨[10, 3, 3, 4], none⟩, ⟨[1, 4, 6, 7], some 8⟩]⟩

theorem row04_checked :
    checkBadChain row04.initial row04.tail = true := by
  decide +kernel

/-- Saved negative index 1419. -/
def row05 : NegativeWitness := ⟨⟨[9, 16], some 2⟩, [⟨[10, 6, 9], none⟩, ⟨[1, 7, 15], some 18⟩, ⟨[2, 15, 11], some 18⟩, ⟨[5, 11, 4], some 18⟩, ⟨[11, 2, 10], some 16⟩, ⟨[2, 4, 3, 8], none⟩]⟩

theorem row05_checked :
    checkBadChain row05.initial row05.tail = true := by
  decide +kernel

/-- Saved negative index 1420. -/
def row06 : NegativeWitness := ⟨⟨[9, 16], some 10⟩, [⟨[10, 6, 8], none⟩, ⟨[1, 7, 14], some 16⟩, ⟨[2, 15, 9], some 14⟩, ⟨[5, 11, 0], some 10⟩, ⟨[11, 2, 2], some 0⟩, ⟨[2, 4, 4, 2], none⟩]⟩

theorem row06_checked :
    checkBadChain row06.initial row06.tail = true := by
  decide +kernel

/-- Saved negative index 1421. -/
def row07 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨177, by decide⟩

theorem row07_checked :
    checkBadChain row07.initial row07.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨177, by decide⟩

/-- Saved negative index 1422. -/
def row08 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨171, by decide⟩

theorem row08_checked :
    checkBadChain row08.initial row08.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨171, by decide⟩

/-- Saved negative index 1423. -/
def row09 : NegativeWitness := ⟨⟨[9, 16], none⟩, [⟨[10, 6], some 14⟩, ⟨[1, 7, 11], none⟩, ⟨[2, 15, 3], none⟩, ⟨[5, 10, 7], none⟩, ⟨[11, 0, 15], none⟩, ⟨[2, 2, 6], some 12⟩, ⟨[4, 4, 13], some 4⟩, ⟨[8, 9, 6], some 10⟩, ⟨[16, 18, 13], some 0⟩, ⟨[7, 16, 13, 4], none⟩, ⟨[15, 13, 7, 9], none⟩, ⟨[6, 10, 11, 16], some 18⟩, ⟨[13, 1, 4, 14], some 18⟩, ⟨[4, 5, 5, 9, 14], none⟩, ⟨[8, 10, 11, 9, 9], none⟩, ⟨[17, 1, 4, 0, 0], none⟩, ⟨[8, 9, 5, 4, 0], some 0⟩]⟩

theorem row09_checked :
    checkBadChain row09.initial row09.tail = true := by
  decide +kernel

/-- Saved negative index 1424. -/
def row10 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨81, by decide⟩

theorem row10_checked :
    checkBadChain row10.initial row10.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨81, by decide⟩

/-- Saved negative index 1425. -/
def row11 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨33, by decide⟩

theorem row11_checked :
    checkBadChain row11.initial row11.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨33, by decide⟩

/-- Saved negative index 1426. -/
def row12 : NegativeWitness := ⟨⟨[9, 17], some 8⟩, [⟨[10, 7, 16], none⟩, ⟨[1, 8, 14], some 14⟩, ⟨[2, 17, 9], some 10⟩, ⟨[5, 15, 0], some 2⟩, ⟨[11, 10, 1], some 4⟩, ⟨[2, 3, 2, 5], none⟩]⟩

theorem row12_checked :
    checkBadChain row12.initial row12.tail = true := by
  decide +kernel

/-- Saved negative index 1427. -/
def row13 : NegativeWitness := ⟨⟨[9, 18], some 2⟩, [⟨[10, 8, 11], none⟩, ⟨[1, 9, 10], some 4⟩, ⟨[3, 9, 0], some 10⟩, ⟨[6, 18, 1], some 0⟩, ⟨[13, 16, 3], some 0⟩, ⟨[4, 11, 10, 3], none⟩, ⟨[9, 3, 1, 7], none⟩]⟩

theorem row13_checked :
    checkBadChain row13.initial row13.tail = true := by
  decide +kernel

/-- Saved negative index 1428. -/
def row14 : NegativeWitness := ⟨⟨[9, 18], some 4⟩, [⟨[10, 8, 13], none⟩, ⟨[1, 9, 12], some 8⟩, ⟨[3, 9, 4], some 18⟩, ⟨[6, 18, 9], some 16⟩, ⟨[13, 17, 0], some 14⟩, ⟨[4, 12, 8, 5], none⟩, ⟨[9, 4, 17, 10], none⟩, ⟨[18, 9, 15, 2], none⟩, ⟨[9, 9, 6, 8], some 4⟩]⟩

theorem row14_checked :
    checkBadChain row14.initial row14.tail = true := by
  decide +kernel

/-- Saved negative index 1429. -/
def row15 : NegativeWitness := ⟨⟨[9, 18], some 6⟩, [⟨[10, 8, 15], none⟩, ⟨[1, 9, 14], some 12⟩, ⟨[3, 9, 9], some 6⟩]⟩

theorem row15_checked :
    checkBadChain row15.initial row15.tail = true := by
  decide +kernel

def rows : List NegativeWitness := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15]

def savedWords : List Word := [⟨[9, 12], none⟩, ⟨[9, 13], some 0⟩, ⟨[9, 13], none⟩, ⟨[9, 14], some 0⟩, ⟨[9, 15], some 2⟩, ⟨[9, 16], some 2⟩, ⟨[9, 16], some 10⟩, ⟨[9, 16], some 14⟩, ⟨[9, 16], some 16⟩, ⟨[9, 16], none⟩, ⟨[9, 16, 14], some 14⟩, ⟨[9, 16, 3, 2], none⟩, ⟨[9, 17], some 8⟩, ⟨[9, 18], some 2⟩, ⟨[9, 18], some 4⟩, ⟨[9, 18], some 6⟩]

theorem rows_checked :
    ∀ r ∈ rows, checkBadChain r.initial r.tail = true := by
  intro r hr
  change r ∈ [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15] at hr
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
end Agent104.DFASafety.NativeSamples.Negative065
