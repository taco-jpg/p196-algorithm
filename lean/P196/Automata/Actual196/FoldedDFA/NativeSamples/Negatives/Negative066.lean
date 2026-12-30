import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core
import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.Checks

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Negative066
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved negative index 1430. -/
def row00 : NegativeWitness := ⟨⟨[9, 18], some 8⟩, [⟨[10, 8, 17], none⟩, ⟨[1, 9, 16], some 16⟩, ⟨[3, 9, 13], some 14⟩, ⟨[7, 9, 7], some 10⟩, ⟨[14, 18, 15], some 0⟩, ⟨[5, 14, 15, 6], none⟩, ⟨[11, 9, 11, 13], none⟩, ⟨[2, 2, 2, 6], some 8⟩]⟩

theorem row00_checked :
    checkBadChain row00.initial row00.tail = true := by
  decide +kernel

/-- Saved negative index 1431. -/
def row01 : NegativeWitness := ⟨⟨[9, 18], some 10⟩, [⟨[10, 8, 10], none⟩, ⟨[1, 9, 9], some 2⟩]⟩

theorem row01_checked :
    checkBadChain row01.initial row01.tail = true := by
  decide +kernel

/-- Saved negative index 1432. -/
def row02 : NegativeWitness := ⟨⟨[9, 2], some 0⟩, []⟩

theorem row02_checked :
    checkBadChain row02.initial row02.tail = true := by
  decide +kernel

/-- Saved negative index 1433. -/
def row03 : NegativeWitness := ⟨⟨[9, 2], some 2⟩, []⟩

theorem row03_checked :
    checkBadChain row03.initial row03.tail = true := by
  decide +kernel

/-- Saved negative index 1434. -/
def row04 : NegativeWitness := ⟨⟨[9, 2], some 4⟩, []⟩

theorem row04_checked :
    checkBadChain row04.initial row04.tail = true := by
  decide +kernel

/-- Saved negative index 1435. -/
def row05 : NegativeWitness := ⟨⟨[9, 2], some 6⟩, []⟩

theorem row05_checked :
    checkBadChain row05.initial row05.tail = true := by
  decide +kernel

/-- Saved negative index 1436. -/
def row06 : NegativeWitness := ⟨⟨[9, 2], some 10⟩, [⟨[18, 5], some 0⟩, ⟨[9, 14, 5], none⟩, ⟨[10, 4, 10], some 10⟩, ⟨[1, 5, 5, 2], none⟩]⟩

theorem row06_checked :
    checkBadChain row06.initial row06.tail = true := by
  decide +kernel

/-- Saved negative index 1437. -/
def row07 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨8, by decide⟩

theorem row07_checked :
    checkBadChain row07.initial row07.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨8, by decide⟩

/-- Saved negative index 1438. -/
def row08 : NegativeWitness := ⟨⟨[9, 2, 0], none⟩, []⟩

theorem row08_checked :
    checkBadChain row08.initial row08.tail = true := by
  decide +kernel

/-- Saved negative index 1439. -/
def row09 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨122, by decide⟩

theorem row09_checked :
    checkBadChain row09.initial row09.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨122, by decide⟩

/-- Saved negative index 1440. -/
def row10 : NegativeWitness := ⟨⟨[9, 3], some 2⟩, []⟩

theorem row10_checked :
    checkBadChain row10.initial row10.tail = true := by
  decide +kernel

/-- Saved negative index 1441. -/
def row11 : NegativeWitness := ⟨⟨[9, 3], some 4⟩, []⟩

theorem row11_checked :
    checkBadChain row11.initial row11.tail = true := by
  decide +kernel

/-- Saved negative index 1442. -/
def row12 : NegativeWitness := ⟨⟨[9, 3], some 6⟩, []⟩

theorem row12_checked :
    checkBadChain row12.initial row12.tail = true := by
  decide +kernel

/-- Saved negative index 1443. -/
def row13 : NegativeWitness := ⟨⟨[9, 3], some 8⟩, []⟩

theorem row13_checked :
    checkBadChain row13.initial row13.tail = true := by
  decide +kernel

/-- Saved negative index 1444. -/
def row14 : NegativeWitness := ⟨⟨[9, 3], some 18⟩, [⟨[18, 7], some 16⟩, ⟨[9, 16, 14], none⟩, ⟨[10, 6, 12], some 10⟩, ⟨[1, 7, 9, 4], none⟩]⟩

theorem row14_checked :
    checkBadChain row14.initial row14.tail = true := by
  decide +kernel

/-- Saved negative index 1445. -/
def row15 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨131, by decide⟩

theorem row15_checked :
    checkBadChain row15.initial row15.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨131, by decide⟩

/-- Saved negative index 1446. -/
def row16 : NegativeWitness := ⟨⟨[9, 3, 1], none⟩, []⟩

theorem row16_checked :
    checkBadChain row16.initial row16.tail = true := by
  decide +kernel

/-- Saved negative index 1447. -/
def row17 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨7, by decide⟩

theorem row17_checked :
    checkBadChain row17.initial row17.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨7, by decide⟩

/-- Saved negative index 1448. -/
def row18 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨25, by decide⟩

theorem row18_checked :
    checkBadChain row18.initial row18.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨25, by decide⟩

/-- Saved negative index 1449. -/
def row19 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨98, by decide⟩

theorem row19_checked :
    checkBadChain row19.initial row19.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨98, by decide⟩

/-- Saved negative index 1450. -/
def row20 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨129, by decide⟩

theorem row20_checked :
    checkBadChain row20.initial row20.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨129, by decide⟩

/-- Saved negative index 1451. -/
def row21 : NegativeWitness := ⟨⟨[9, 4], some 0⟩, []⟩

theorem row21_checked :
    checkBadChain row21.initial row21.tail = true := by
  decide +kernel

/-- Saved negative index 1452. -/
def row22 : NegativeWitness := ⟨⟨[9, 4], some 6⟩, []⟩

theorem row22_checked :
    checkBadChain row22.initial row22.tail = true := by
  decide +kernel

/-- Saved negative index 1453. -/
def row23 : NegativeWitness := ⟨⟨[9, 4], some 10⟩, [⟨[18, 9], some 0⟩, ⟨[9, 8, 10], none⟩, ⟨[18, 17, 1], none⟩, ⟨[9, 17, 9], some 2⟩, ⟨[10, 7, 7, 12], none⟩, ⟨[1, 8, 14, 10], some 6⟩, ⟨[2, 17, 9, 1], some 14⟩, ⟨[5, 14, 9, 4], some 8⟩, ⟨[11, 8, 9, 9], some 16⟩, ⟨[2, 10, 18, 9, 6], none⟩, ⟨[5, 1, 17, 9, 13], none⟩, ⟨[10, 3, 15, 0, 8], none⟩, ⟨[1, 4, 9, 6, 8], some 16⟩, ⟨[2, 8, 18, 12, 17], some 12⟩, ⟨[4, 17, 17, 6, 16], some 6⟩, ⟨[9, 15, 15, 14, 12], some 14⟩, ⟨[10, 5, 12, 11, 8, 8], none⟩, ⟨[1, 6, 8, 5, 10, 16], some 16⟩, ⟨[2, 12, 16, 11, 1, 14], some 14⟩, ⟨[5, 5, 14, 3, 4, 9], some 10⟩, ⟨[10, 11, 8, 7, 9, 9], some 0⟩, ⟨[1, 3, 10, 15, 16, 18, 9], none⟩, ⟨[2, 7, 1, 12, 14, 18, 0], none⟩, ⟨[4, 14, 3, 5, 10, 17, 1], none⟩, ⟨[9, 8, 7, 11, 1, 15, 3], none⟩, ⟨[18, 16, 15, 2, 4, 10, 7], none⟩, ⟨[9, 16, 13, 8, 6, 5, 8], some 14⟩, ⟨[10, 6, 11, 12, 14, 11, 13, 13], none⟩, ⟨[1, 7, 8, 5, 8, 7, 6, 8], some 8⟩]⟩

theorem row23_checked :
    checkBadChain row23.initial row23.tail = true := by
  decide +kernel

def rows : List NegativeWitness := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23]

def savedWords : List Word := [⟨[9, 18], some 8⟩, ⟨[9, 18], some 10⟩, ⟨[9, 2], some 0⟩, ⟨[9, 2], some 2⟩, ⟨[9, 2], some 4⟩, ⟨[9, 2], some 6⟩, ⟨[9, 2], some 10⟩, ⟨[9, 2], none⟩, ⟨[9, 2, 0], none⟩, ⟨[9, 3], some 0⟩, ⟨[9, 3], some 2⟩, ⟨[9, 3], some 4⟩, ⟨[9, 3], some 6⟩, ⟨[9, 3], some 8⟩, ⟨[9, 3], some 18⟩, ⟨[9, 3], none⟩, ⟨[9, 3, 1], none⟩, ⟨[9, 3, 2], none⟩, ⟨[9, 3, 3, 2], none⟩, ⟨[9, 3, 7], some 0⟩, ⟨[9, 3, 7], none⟩, ⟨[9, 4], some 0⟩, ⟨[9, 4], some 6⟩, ⟨[9, 4], some 10⟩]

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
end Agent104.DFASafety.NativeSamples.Negative066
