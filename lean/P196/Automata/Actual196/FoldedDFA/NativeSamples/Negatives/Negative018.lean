import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Negative018
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved negative index 406. -/
def row00 : NegativeWitness := ⟨⟨[16], some 16⟩, [⟨[7, 14], none⟩, ⟨[15, 9], none⟩, ⟨[6, 6], some 0⟩]⟩

theorem row00_checked :
    checkBadChain row00.initial row00.tail = true := by
  decide +kernel

/-- Saved negative index 407. -/
def row01 : NegativeWitness := ⟨⟨[16], some 18⟩, [⟨[7, 16], none⟩, ⟨[15, 13], none⟩, ⟨[6, 10], some 8⟩, ⟨[13, 0], some 18⟩, ⟨[4, 4, 9], none⟩]⟩

theorem row01_checked :
    checkBadChain row01.initial row01.tail = true := by
  decide +kernel

/-- Saved negative index 408. -/
def row02 : NegativeWitness := ⟨⟨[16], none⟩, [⟨[7], some 14⟩, ⟨[15], some 8⟩, ⟨[6, 14], none⟩, ⟨[13, 9], none⟩, ⟨[4, 4], some 0⟩]⟩

theorem row02_checked :
    checkBadChain row02.initial row02.tail = true := by
  decide +kernel

/-- Saved negative index 409. -/
def row03 : NegativeWitness := ⟨⟨[17], some 0⟩, [⟨[8, 8], none⟩]⟩

theorem row03_checked :
    checkBadChain row03.initial row03.tail = true := by
  decide +kernel

/-- Saved negative index 410. -/
def row04 : NegativeWitness := ⟨⟨[17], some 2⟩, [⟨[8, 10], none⟩, ⟨[17, 1], none⟩, ⟨[8, 9], some 2⟩]⟩

theorem row04_checked :
    checkBadChain row04.initial row04.tail = true := by
  decide +kernel

/-- Saved negative index 411. -/
def row05 : NegativeWitness := ⟨⟨[17], some 4⟩, [⟨[8, 12], none⟩, ⟨[17, 5], none⟩, ⟨[8, 13], some 10⟩, ⟨[17, 7], some 2⟩, ⟨[8, 15, 9], none⟩, ⟨[17, 11, 0], none⟩, ⟨[8, 10, 2], some 0⟩, ⟨[17, 0, 5], some 0⟩, ⟨[8, 8, 5, 5], none⟩]⟩

theorem row05_checked :
    checkBadChain row05.initial row05.tail = true := by
  decide +kernel

/-- Saved negative index 412. -/
def row06 : NegativeWitness := ⟨⟨[17], some 6⟩, [⟨[8, 14], none⟩, ⟨[17, 9], none⟩, ⟨[8, 8], some 0⟩]⟩

theorem row06_checked :
    checkBadChain row06.initial row06.tail = true := by
  decide +kernel

/-- Saved negative index 413. -/
def row07 : NegativeWitness := ⟨⟨[17], some 8⟩, [⟨[8, 16], none⟩, ⟨[17, 13], none⟩, ⟨[8, 12], some 8⟩, ⟨[17, 4], some 18⟩, ⟨[8, 12, 13], none⟩, ⟨[17, 5, 8], none⟩, ⟨[8, 13, 13], some 16⟩, ⟨[17, 7, 8], some 14⟩, ⟨[8, 15, 15, 13], none⟩, ⟨[17, 11, 12, 8], none⟩, ⟨[8, 10, 5, 11], some 16⟩, ⟨[17, 0, 12, 3], some 14⟩, ⟨[8, 8, 3, 6, 8], none⟩]⟩

theorem row07_checked :
    checkBadChain row07.initial row07.tail = true := by
  decide +kernel

/-- Saved negative index 414. -/
def row08 : NegativeWitness := ⟨⟨[17], some 10⟩, [⟨[8, 9], none⟩]⟩

theorem row08_checked :
    checkBadChain row08.initial row08.tail = true := by
  decide +kernel

/-- Saved negative index 415. -/
def row09 : NegativeWitness := ⟨⟨[17], some 16⟩, [⟨[8, 15], none⟩, ⟨[17, 11], none⟩, ⟨[8, 10], some 4⟩, ⟨[17, 0], some 10⟩, ⟨[8, 8, 1], none⟩]⟩

theorem row09_checked :
    checkBadChain row09.initial row09.tail = true := by
  decide +kernel

/-- Saved negative index 416. -/
def row10 : NegativeWitness := ⟨⟨[17], some 18⟩, [⟨[8, 17], none⟩, ⟨[17, 15], none⟩, ⟨[8, 14], some 12⟩, ⟨[17, 9], some 6⟩, ⟨[8, 7, 16], none⟩, ⟨[16, 15, 13], none⟩, ⟨[7, 13, 10], some 8⟩, ⟨[15, 7, 1], some 18⟩, ⟨[6, 13, 8, 10], none⟩, ⟨[13, 6, 18, 1], none⟩, ⟨[4, 10, 15, 10], some 2⟩, ⟨[9, 1, 12, 1], some 6⟩, ⟨[18, 3, 4, 3], some 12⟩, ⟨[9, 12, 7, 7, 6], none⟩, ⟨[10, 2, 10, 14, 13], some 12⟩, ⟨[1, 3, 3, 6, 9, 7], none⟩]⟩

theorem row10_checked :
    checkBadChain row10.initial row10.tail = true := by
  decide +kernel

def rows : List NegativeWitness := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10]

def savedWords : List Word := [⟨[16], some 16⟩, ⟨[16], some 18⟩, ⟨[16], none⟩, ⟨[17], some 0⟩, ⟨[17], some 2⟩, ⟨[17], some 4⟩, ⟨[17], some 6⟩, ⟨[17], some 8⟩, ⟨[17], some 10⟩, ⟨[17], some 16⟩, ⟨[17], some 18⟩]

theorem rows_checked :
    ∀ r ∈ rows, checkBadChain r.initial r.tail = true := by
  intro r hr
  change r ∈ [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10] at hr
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
end Agent104.DFASafety.NativeSamples.Negative018
