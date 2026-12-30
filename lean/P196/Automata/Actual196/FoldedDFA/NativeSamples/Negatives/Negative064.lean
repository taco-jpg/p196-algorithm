import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core
import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.Checks

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Negative064
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved negative index 1390. -/
def row00 : NegativeWitness := ⟨⟨[8, 9], some 0⟩, []⟩

theorem row00_checked :
    checkBadChain row00.initial row00.tail = true := by
  decide +kernel

/-- Saved negative index 1391. -/
def row01 : NegativeWitness := ⟨⟨[8, 9], some 10⟩, [⟨[17, 9], some 0⟩, ⟨[8, 7, 10], none⟩, ⟨[16, 15, 1], none⟩, ⟨[7, 13, 7], some 2⟩, ⟨[15, 6, 15], some 4⟩, ⟨[6, 12, 12, 10], none⟩, ⟨[13, 5, 6, 2], none⟩, ⟨[4, 9, 11, 8], some 4⟩, ⟨[9, 9, 2, 17], some 8⟩, ⟨[18, 18, 5, 14], some 18⟩, ⟨[9, 18, 14, 10, 14], none⟩, ⟨[10, 8, 14, 6, 6], some 10⟩, ⟨[1, 9, 13, 11, 12, 7], none⟩, ⟨[3, 9, 7, 4, 5, 15], none⟩, ⟨[6, 18, 14, 8, 11, 11], none⟩, ⟨[13, 17, 9, 18, 3, 4], none⟩, ⟨[4, 12, 8, 9, 12, 7], some 8⟩, ⟨[9, 4, 18, 9, 4, 15], some 16⟩, ⟨[18, 9, 16, 9, 10, 11], some 14⟩, ⟨[9, 9, 7, 7, 1, 3, 7], none⟩]⟩

theorem row01_checked :
    checkBadChain row01.initial row01.tail = true := by
  decide +kernel

/-- Saved negative index 1392. -/
def row02 : NegativeWitness := ⟨⟨[8, 9], none⟩, []⟩

theorem row02_checked :
    checkBadChain row02.initial row02.tail = true := by
  decide +kernel

/-- Saved negative index 1393. -/
def row03 : NegativeWitness := ⟨⟨[8], some 0⟩, []⟩

theorem row03_checked :
    checkBadChain row03.initial row03.tail = true := by
  decide +kernel

/-- Saved negative index 1394. -/
def row04 : NegativeWitness := ⟨⟨[8], some 2⟩, []⟩

theorem row04_checked :
    checkBadChain row04.initial row04.tail = true := by
  decide +kernel

/-- Saved negative index 1395. -/
def row05 : NegativeWitness := ⟨⟨[8], some 4⟩, []⟩

theorem row05_checked :
    checkBadChain row05.initial row05.tail = true := by
  decide +kernel

/-- Saved negative index 1396. -/
def row06 : NegativeWitness := ⟨⟨[8], some 6⟩, []⟩

theorem row06_checked :
    checkBadChain row06.initial row06.tail = true := by
  decide +kernel

/-- Saved negative index 1397. -/
def row07 : NegativeWitness := ⟨⟨[8], some 8⟩, []⟩

theorem row07_checked :
    checkBadChain row07.initial row07.tail = true := by
  decide +kernel

/-- Saved negative index 1398. -/
def row08 : NegativeWitness := ⟨⟨[8], some 10⟩, [⟨[17], some 0⟩, ⟨[8, 8], none⟩]⟩

theorem row08_checked :
    checkBadChain row08.initial row08.tail = true := by
  decide +kernel

/-- Saved negative index 1399. -/
def row09 : NegativeWitness := ⟨⟨[8], some 12⟩, [⟨[17], some 4⟩, ⟨[8, 12], none⟩, ⟨[17, 5], none⟩, ⟨[8, 13], some 10⟩, ⟨[17, 7], some 2⟩, ⟨[8, 15, 9], none⟩, ⟨[17, 11, 0], none⟩, ⟨[8, 10, 2], some 0⟩, ⟨[17, 0, 5], some 0⟩, ⟨[8, 8, 5, 5], none⟩]⟩

theorem row09_checked :
    checkBadChain row09.initial row09.tail = true := by
  decide +kernel

/-- Saved negative index 1400. -/
def row10 : NegativeWitness := ⟨⟨[8], some 14⟩, [⟨[17], some 8⟩, ⟨[8, 16], none⟩, ⟨[17, 13], none⟩, ⟨[8, 12], some 8⟩, ⟨[17, 4], some 18⟩, ⟨[8, 12, 13], none⟩, ⟨[17, 5, 8], none⟩, ⟨[8, 13, 13], some 16⟩, ⟨[17, 7, 8], some 14⟩, ⟨[8, 15, 15, 13], none⟩, ⟨[17, 11, 12, 8], none⟩, ⟨[8, 10, 5, 11], some 16⟩, ⟨[17, 0, 12, 3], some 14⟩, ⟨[8, 8, 3, 6, 8], none⟩]⟩

theorem row10_checked :
    checkBadChain row10.initial row10.tail = true := by
  decide +kernel

/-- Saved negative index 1401. -/
def row11 : NegativeWitness := ⟨⟨[8], some 18⟩, [⟨[17], some 16⟩, ⟨[8, 15], none⟩, ⟨[17, 11], none⟩, ⟨[8, 10], some 4⟩, ⟨[17, 0], some 10⟩, ⟨[8, 8, 1], none⟩]⟩

theorem row11_checked :
    checkBadChain row11.initial row11.tail = true := by
  decide +kernel

/-- Saved negative index 1402. -/
def row12 : NegativeWitness := ⟨⟨[8], none⟩, []⟩

theorem row12_checked :
    checkBadChain row12.initial row12.tail = true := by
  decide +kernel

/-- Saved negative index 1403. -/
def row13 : NegativeWitness := ⟨⟨[9, 0], some 0⟩, []⟩

theorem row13_checked :
    checkBadChain row13.initial row13.tail = true := by
  decide +kernel

/-- Saved negative index 1404. -/
def row14 : NegativeWitness := ⟨⟨[9, 0], some 2⟩, []⟩

theorem row14_checked :
    checkBadChain row14.initial row14.tail = true := by
  decide +kernel

/-- Saved negative index 1405. -/
def row15 : NegativeWitness := ⟨⟨[9, 0], none⟩, []⟩

theorem row15_checked :
    checkBadChain row15.initial row15.tail = true := by
  decide +kernel

/-- Saved negative index 1406. -/
def row16 : NegativeWitness := ⟨⟨[9, 1], some 2⟩, []⟩

theorem row16_checked :
    checkBadChain row16.initial row16.tail = true := by
  decide +kernel

/-- Saved negative index 1407. -/
def row17 : NegativeWitness := ⟨⟨[9, 1], none⟩, []⟩

theorem row17_checked :
    checkBadChain row17.initial row17.tail = true := by
  decide +kernel

/-- Saved negative index 1408. -/
def row18 : NegativeWitness := ⟨⟨[9, 1, 9], none⟩, []⟩

theorem row18_checked :
    checkBadChain row18.initial row18.tail = true := by
  decide +kernel

/-- Saved negative index 1409. -/
def row19 : NegativeWitness := ⟨⟨[9, 10], some 0⟩, [⟨[10, 0, 1], none⟩, ⟨[1, 1, 1], some 2⟩]⟩

theorem row19_checked :
    checkBadChain row19.initial row19.tail = true := by
  decide +kernel

/-- Saved negative index 1410. -/
def row20 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨42, by decide⟩

theorem row20_checked :
    checkBadChain row20.initial row20.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨42, by decide⟩

/-- Saved negative index 1411. -/
def row21 : NegativeWitness := ⟨⟨[9, 11], some 0⟩, [⟨[10, 1, 2], none⟩, ⟨[1, 2, 3], some 4⟩]⟩

theorem row21_checked :
    checkBadChain row21.initial row21.tail = true := by
  decide +kernel

/-- Saved negative index 1412. -/
def row22 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨58, by decide⟩

theorem row22_checked :
    checkBadChain row22.initial row22.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨58, by decide⟩

/-- Saved negative index 1413. -/
def row23 : NegativeWitness := ⟨⟨[9, 12], some 2⟩, [⟨[10, 2, 5], none⟩, ⟨[1, 3, 7], some 10⟩, ⟨[2, 6, 15], some 0⟩, ⟨[4, 13, 10], some 2⟩, ⟨[9, 7, 1], some 6⟩]⟩

theorem row23_checked :
    checkBadChain row23.initial row23.tail = true := by
  decide +kernel

def rows : List NegativeWitness := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23]

def savedWords : List Word := [⟨[8, 9], some 0⟩, ⟨[8, 9], some 10⟩, ⟨[8, 9], none⟩, ⟨[8], some 0⟩, ⟨[8], some 2⟩, ⟨[8], some 4⟩, ⟨[8], some 6⟩, ⟨[8], some 8⟩, ⟨[8], some 10⟩, ⟨[8], some 12⟩, ⟨[8], some 14⟩, ⟨[8], some 18⟩, ⟨[8], none⟩, ⟨[9, 0], some 0⟩, ⟨[9, 0], some 2⟩, ⟨[9, 0], none⟩, ⟨[9, 1], some 2⟩, ⟨[9, 1], none⟩, ⟨[9, 1, 9], none⟩, ⟨[9, 10], some 0⟩, ⟨[9, 10], none⟩, ⟨[9, 11], some 0⟩, ⟨[9, 11, 10], none⟩, ⟨[9, 12], some 2⟩]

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
end Agent104.DFASafety.NativeSamples.Negative064
