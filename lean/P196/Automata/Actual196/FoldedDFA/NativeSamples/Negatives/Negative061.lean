import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Negative061
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved negative index 1349. -/
def row00 : NegativeWitness := ⟨⟨[8, 1], some 4⟩, []⟩

theorem row00_checked :
    checkBadChain row00.initial row00.tail = true := by
  decide +kernel

/-- Saved negative index 1350. -/
def row01 : NegativeWitness := ⟨⟨[8, 1], some 10⟩, [⟨[16, 3], some 0⟩, ⟨[7, 10, 3], none⟩, ⟨[15, 0, 7], none⟩, ⟨[6, 6, 7], some 14⟩, ⟨[12, 12, 15], some 8⟩, ⟨[3, 6, 9, 14], none⟩, ⟨[6, 13, 9, 9], none⟩, ⟨[13, 7, 0, 0], none⟩, ⟨[4, 11, 7, 0], some 0⟩, ⟨[9, 2, 15, 0], some 0⟩, ⟨[18, 5, 10, 1], some 0⟩, ⟨[9, 14, 6, 2, 1], none⟩, ⟨[10, 4, 11, 8, 3], some 2⟩, ⟨[1, 5, 6, 10, 11, 5], none⟩, ⟨[2, 10, 13, 1, 3, 11], none⟩, ⟨[5, 1, 7, 3, 7, 3], none⟩]⟩

theorem row01_checked :
    checkBadChain row01.initial row01.tail = true := by
  decide +kernel

/-- Saved negative index 1351. -/
def row02 : NegativeWitness := ⟨⟨[8, 1], none⟩, []⟩

theorem row02_checked :
    checkBadChain row02.initial row02.tail = true := by
  decide +kernel

/-- Saved negative index 1352. -/
def row03 : NegativeWitness := ⟨⟨[8, 10], some 2⟩, [⟨[17, 0], some 6⟩, ⟨[8, 8, 6], none⟩]⟩

theorem row03_checked :
    checkBadChain row03.initial row03.tail = true := by
  decide +kernel

/-- Saved negative index 1353. -/
def row04 : NegativeWitness := ⟨⟨[8, 10], some 10⟩, [⟨[17, 1], some 2⟩, ⟨[8, 9, 3], none⟩]⟩

theorem row04_checked :
    checkBadChain row04.initial row04.tail = true := by
  decide +kernel

/-- Saved negative index 1354. -/
def row05 : NegativeWitness := ⟨⟨[8, 11], some 6⟩, [⟨[17, 2], some 14⟩, ⟨[8, 10, 7], none⟩, ⟨[17, 0, 15], none⟩, ⟨[8, 8, 6], some 12⟩, ⟨[16, 16, 13], some 4⟩, ⟨[7, 14, 11, 8], none⟩, ⟨[15, 9, 3, 17], none⟩, ⟨[6, 5, 13, 11], some 16⟩, ⟨[12, 11, 7, 4], some 14⟩, ⟨[3, 5, 9, 11, 9], none⟩, ⟨[6, 11, 9, 3, 0], none⟩, ⟨[13, 2, 9, 7, 0], none⟩, ⟨[4, 6, 11, 16, 7], some 0⟩, ⟨[8, 13, 3, 13, 15], some 0⟩, ⟨[17, 6, 8, 7, 11], some 2⟩, ⟨[8, 14, 14, 15, 9, 4], none⟩, ⟨[17, 9, 10, 11, 9, 9], none⟩, ⟨[8, 8, 1, 3, 2, 0], some 0⟩]⟩

theorem row05_checked :
    checkBadChain row05.initial row05.tail = true := by
  decide +kernel

/-- Saved negative index 1355. -/
def row06 : NegativeWitness := ⟨⟨[8, 11], some 12⟩, [⟨[17, 3], some 6⟩, ⟨[8, 11, 9], none⟩, ⟨[17, 3, 0], none⟩, ⟨[8, 11, 3], some 0⟩, ⟨[17, 2, 7], some 0⟩, ⟨[8, 10, 9, 7], none⟩, ⟨[17, 0, 9, 15], none⟩, ⟨[8, 8, 10, 5], some 12⟩, ⟨[16, 17, 0, 12], some 4⟩, ⟨[7, 15, 8, 3, 7], none⟩, ⟨[15, 10, 17, 6, 14], none⟩, ⟨[6, 7, 9, 14, 11], some 10⟩, ⟨[12, 15, 9, 9, 4], some 2⟩, ⟨[3, 9, 5, 9, 14, 6], none⟩, ⟨[6, 18, 11, 9, 8, 13], none⟩, ⟨[13, 17, 3, 9, 18, 7], none⟩, ⟨[4, 12, 11, 13, 8, 16], some 14⟩, ⟨[9, 5, 4, 7, 18, 13], some 10⟩, ⟨[18, 10, 8, 15, 17, 8], some 2⟩, ⟨[9, 10, 9, 14, 14, 16, 10], none⟩, ⟨[10, 0, 1, 5, 10, 12, 8], some 2⟩, ⟨[1, 1, 1, 6, 6, 4, 11, 10], none⟩, ⟨[2, 2, 2, 12, 12, 9, 3, 2], none⟩, ⟨[4, 4, 5, 5, 5, 9, 7, 4], none⟩]⟩

theorem row06_checked :
    checkBadChain row06.initial row06.tail = true := by
  decide +kernel

/-- Saved negative index 1356. -/
def row07 : NegativeWitness := ⟨⟨[8, 11], none⟩, [⟨[17, 3], none⟩, ⟨[8, 11], some 6⟩, ⟨[17, 2], some 14⟩, ⟨[8, 10, 7], none⟩, ⟨[17, 0, 15], none⟩, ⟨[8, 8, 6], some 12⟩, ⟨[16, 16, 13], some 4⟩, ⟨[7, 14, 11, 8], none⟩, ⟨[15, 9, 3, 17], none⟩, ⟨[6, 5, 13, 11], some 16⟩, ⟨[12, 11, 7, 4], some 14⟩, ⟨[3, 5, 9, 11, 9], none⟩, ⟨[6, 11, 9, 3, 0], none⟩, ⟨[13, 2, 9, 7, 0], none⟩, ⟨[4, 6, 11, 16, 7], some 0⟩, ⟨[8, 13, 3, 13, 15], some 0⟩, ⟨[17, 6, 8, 7, 11], some 2⟩, ⟨[8, 14, 14, 15, 9, 4], none⟩, ⟨[17, 9, 10, 11, 9, 9], none⟩, ⟨[8, 8, 1, 3, 2, 0], some 0⟩]⟩

theorem row07_checked :
    checkBadChain row07.initial row07.tail = true := by
  decide +kernel

def rows : List NegativeWitness := [row00, row01, row02, row03, row04, row05, row06, row07]

def savedWords : List Word := [⟨[8, 1], some 4⟩, ⟨[8, 1], some 10⟩, ⟨[8, 1], none⟩, ⟨[8, 10], some 2⟩, ⟨[8, 10], some 10⟩, ⟨[8, 11], some 6⟩, ⟨[8, 11], some 12⟩, ⟨[8, 11], none⟩]

theorem rows_checked :
    ∀ r ∈ rows, checkBadChain r.initial r.tail = true := by
  intro r hr
  change r ∈ [row00, row01, row02, row03, row04, row05, row06, row07] at hr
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
end Agent104.DFASafety.NativeSamples.Negative061
