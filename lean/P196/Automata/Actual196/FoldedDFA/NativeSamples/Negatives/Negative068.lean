import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core
import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.Checks

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Negative068
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved negative index 1478. -/
def row00 : NegativeWitness := ⟨⟨[9, 9], none⟩, []⟩

theorem row00_checked :
    checkBadChain row00.initial row00.tail = true := by
  decide +kernel

/-- Saved negative index 1479. -/
def row01 : NegativeWitness := ⟨⟨[9, 9, 0], none⟩, []⟩

theorem row01_checked :
    checkBadChain row01.initial row01.tail = true := by
  decide +kernel

/-- Saved negative index 1480. -/
def row02 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨132, by decide⟩

theorem row02_checked :
    checkBadChain row02.initial row02.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨132, by decide⟩

/-- Saved negative index 1481. -/
def row03 : NegativeWitness := ⟨⟨[9], some 2⟩, []⟩

theorem row03_checked :
    checkBadChain row03.initial row03.tail = true := by
  decide +kernel

/-- Saved negative index 1482. -/
def row04 : NegativeWitness := ⟨⟨[9], some 4⟩, []⟩

theorem row04_checked :
    checkBadChain row04.initial row04.tail = true := by
  decide +kernel

/-- Saved negative index 1483. -/
def row05 : NegativeWitness := ⟨⟨[9], some 6⟩, []⟩

theorem row05_checked :
    checkBadChain row05.initial row05.tail = true := by
  decide +kernel

/-- Saved negative index 1484. -/
def row06 : NegativeWitness := ⟨⟨[9], some 8⟩, []⟩

theorem row06_checked :
    checkBadChain row06.initial row06.tail = true := by
  decide +kernel

/-- Saved negative index 1485. -/
def row07 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨121, by decide⟩

theorem row07_checked :
    checkBadChain row07.initial row07.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨121, by decide⟩

/-- Saved negative index 1486. -/
def row08 : NegativeWitness := ⟨⟨[9], some 12⟩, [⟨[10, 2], none⟩, ⟨[1, 3], some 4⟩]⟩

theorem row08_checked :
    checkBadChain row08.initial row08.tail = true := by
  decide +kernel

/-- Saved negative index 1487. -/
def row09 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨138, by decide⟩

theorem row09_checked :
    checkBadChain row09.initial row09.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨138, by decide⟩

/-- Saved negative index 1488. -/
def row10 : NegativeWitness := ⟨⟨[9], some 16⟩, [⟨[10, 6], none⟩, ⟨[1, 7], some 12⟩, ⟨[2, 15], some 4⟩, ⟨[5, 10], some 10⟩, ⟨[11, 1], some 2⟩, ⟨[2, 3, 3], none⟩]⟩

theorem row10_checked :
    checkBadChain row10.initial row10.tail = true := by
  decide +kernel

/-- Saved negative index 1489. -/
def row11 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨135, by decide⟩

theorem row11_checked :
    checkBadChain row11.initial row11.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨135, by decide⟩

/-- Saved negative index 1490. -/
def row12 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨141, by decide⟩

theorem row12_checked :
    checkBadChain row12.initial row12.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨141, by decide⟩

def rows : List NegativeWitness := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12]

def savedWords : List Word := [⟨[9, 9], none⟩, ⟨[9, 9, 0], none⟩, ⟨[9], some 0⟩, ⟨[9], some 2⟩, ⟨[9], some 4⟩, ⟨[9], some 6⟩, ⟨[9], some 8⟩, ⟨[9], some 10⟩, ⟨[9], some 12⟩, ⟨[9], some 14⟩, ⟨[9], some 16⟩, ⟨[9], some 18⟩, ⟨[9], none⟩]

theorem rows_checked :
    ∀ r ∈ rows, checkBadChain r.initial r.tail = true := by
  intro r hr
  change r ∈ [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12] at hr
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
end Agent104.DFASafety.NativeSamples.Negative068
