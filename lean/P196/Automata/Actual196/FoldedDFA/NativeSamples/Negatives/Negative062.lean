import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Negative062
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved negative index 1357. -/
def row00 : NegativeWitness := ⟨⟨[8, 12], some 12⟩, [⟨[17, 5], some 6⟩, ⟨[8, 13, 11], none⟩, ⟨[17, 7, 4], none⟩, ⟨[8, 15, 11], some 8⟩, ⟨[17, 11, 3], some 18⟩, ⟨[8, 10, 5, 12], none⟩, ⟨[17, 0, 12, 5], none⟩, ⟨[8, 8, 3, 8], some 10⟩, ⟨[16, 16, 6, 17], some 0⟩, ⟨[7, 14, 13, 14, 8], none⟩, ⟨[15, 9, 8, 9, 17], none⟩, ⟨[6, 5, 18, 18, 7], some 16⟩, ⟨[12, 11, 17, 17, 16], some 12⟩, ⟨[3, 5, 10, 16, 15, 10], none⟩, ⟨[6, 11, 1, 14, 12, 2], none⟩, ⟨[13, 2, 4, 9, 5, 5], none⟩, ⟨[4, 6, 6, 13, 14, 10], some 10⟩, ⟨[8, 12, 13, 7, 10, 2], some 2⟩, ⟨[17, 5, 7, 16, 0, 5], some 4⟩, ⟨[8, 13, 12, 14, 7, 5, 9], none⟩, ⟨[17, 7, 6, 9, 15, 10, 18], none⟩, ⟨[8, 15, 13, 16, 5, 7, 10], some 18⟩, ⟨[17, 11, 8, 13, 11, 15, 1], some 18⟩, ⟨[8, 10, 10, 12, 6, 8, 7, 10], none⟩, ⟨[17, 1, 2, 5, 13, 16, 15, 1], none⟩, ⟨[8, 9, 3, 7, 9, 11, 13, 7], some 2⟩, ⟨[16, 18, 6, 15, 9, 3, 7, 15], some 4⟩, ⟨[7, 16, 15, 12, 5, 13, 10, 13, 10], none⟩, ⟨[15, 13, 12, 5, 12, 7, 2, 8, 2], none⟩, ⟨[6, 10, 7, 8, 8, 10, 9, 10, 10], some 4⟩, ⟨[13, 0, 15, 16, 17, 1, 0, 2, 1], some 10⟩, ⟨[4, 4, 6, 13, 15, 9, 1, 2, 3, 2], none⟩, ⟨[8, 8, 13, 7, 11, 9, 3, 4, 6, 4], none⟩, ⟨[16, 17, 6, 16, 2, 9, 7, 8, 12, 8], none⟩, ⟨[7, 15, 14, 13, 9, 11, 16, 15, 11, 11], some 16⟩, ⟨[15, 11, 10, 8, 0, 4, 14, 12, 4, 4], some 14⟩, ⟨[6, 8, 3, 9, 8, 4, 9, 8, 7, 8, 9], none⟩]⟩

theorem row00_checked :
    checkBadChain row00.initial row00.tail = true := by
  decide +kernel

/-- Saved negative index 1358. -/
def row01 : NegativeWitness := ⟨⟨[8, 12], some 14⟩, [⟨[17, 5], some 10⟩, ⟨[8, 13, 6], none⟩, ⟨[17, 6, 13], none⟩, ⟨[8, 14, 10], some 8⟩, ⟨[17, 9, 1], some 18⟩, ⟨[8, 7, 11, 10], none⟩, ⟨[16, 15, 3, 2], none⟩, ⟨[7, 13, 9, 5], some 4⟩, ⟨[15, 6, 9, 11], some 8⟩, ⟨[6, 12, 16, 1, 10], none⟩, ⟨[13, 5, 13, 4, 1], none⟩, ⟨[4, 9, 9, 8, 5], some 2⟩]⟩

theorem row01_checked :
    checkBadChain row01.initial row01.tail = true := by
  decide +kernel

/-- Saved negative index 1359. -/
def row02 : NegativeWitness := ⟨⟨[8, 13], some 8⟩, [⟨[17, 6], some 18⟩, ⟨[8, 14, 15], none⟩, ⟨[17, 9, 12], none⟩, ⟨[8, 8, 3], some 6⟩]⟩

theorem row02_checked :
    checkBadChain row02.initial row02.tail = true := by
  decide +kernel

/-- Saved negative index 1360. -/
def row03 : NegativeWitness := ⟨⟨[8, 14], some 6⟩, [⟨[17, 8], some 14⟩, ⟨[8, 16, 13], none⟩, ⟨[17, 13, 8], none⟩, ⟨[8, 12, 12], some 16⟩, ⟨[17, 5, 6], some 14⟩, ⟨[8, 13, 11, 11], none⟩, ⟨[17, 7, 4, 4], none⟩, ⟨[8, 15, 11, 8], some 8⟩, ⟨[17, 11, 3, 17], some 16⟩, ⟨[8, 10, 5, 11, 15], none⟩, ⟨[17, 0, 12, 3, 12], none⟩, ⟨[8, 8, 3, 6, 6], some 6⟩]⟩

theorem row03_checked :
    checkBadChain row03.initial row03.tail = true := by
  decide +kernel

/-- Saved negative index 1361. -/
def row04 : NegativeWitness := ⟨⟨[8, 2], some 6⟩, []⟩

theorem row04_checked :
    checkBadChain row04.initial row04.tail = true := by
  decide +kernel

/-- Saved negative index 1362. -/
def row05 : NegativeWitness := ⟨⟨[8, 2], some 10⟩, [⟨[16, 5], some 0⟩, ⟨[7, 12, 5], none⟩, ⟨[15, 4, 11], none⟩, ⟨[6, 10, 6], some 4⟩, ⟨[13, 0, 13], some 8⟩, ⟨[4, 4, 4, 12], none⟩, ⟨[8, 8, 9, 5], none⟩]⟩

theorem row05_checked :
    checkBadChain row05.initial row05.tail = true := by
  decide +kernel

/-- Saved negative index 1363. -/
def row06 : NegativeWitness := ⟨⟨[8, 2], some 14⟩, [⟨[16, 5], some 8⟩, ⟨[7, 12, 13], none⟩, ⟨[15, 5, 8], none⟩, ⟨[6, 11, 13], some 16⟩, ⟨[13, 3, 8], some 14⟩, ⟨[4, 7, 11, 13], none⟩, ⟨[8, 15, 3, 8], none⟩, ⟨[17, 10, 7, 16], none⟩, ⟨[8, 9, 8, 14], some 14⟩, ⟨[16, 18, 17, 9], some 10⟩, ⟨[7, 16, 17, 8, 1], none⟩, ⟨[15, 13, 15, 17, 2], none⟩, ⟨[6, 10, 10, 14, 10], some 4⟩, ⟨[13, 1, 2, 10, 1], some 10⟩, ⟨[4, 5, 3, 3, 2, 2], none⟩]⟩

theorem row06_checked :
    checkBadChain row06.initial row06.tail = true := by
  decide +kernel

/-- Saved negative index 1364. -/
def row07 : NegativeWitness := ⟨⟨[8, 2], none⟩, []⟩

theorem row07_checked :
    checkBadChain row07.initial row07.tail = true := by
  decide +kernel

/-- Saved negative index 1365. -/
def row08 : NegativeWitness := ⟨⟨[8, 2, 7], none⟩, []⟩

theorem row08_checked :
    checkBadChain row08.initial row08.tail = true := by
  decide +kernel

def rows : List NegativeWitness := [row00, row01, row02, row03, row04, row05, row06, row07, row08]

def savedWords : List Word := [⟨[8, 12], some 12⟩, ⟨[8, 12], some 14⟩, ⟨[8, 13], some 8⟩, ⟨[8, 14], some 6⟩, ⟨[8, 2], some 6⟩, ⟨[8, 2], some 10⟩, ⟨[8, 2], some 14⟩, ⟨[8, 2], none⟩, ⟨[8, 2, 7], none⟩]

theorem rows_checked :
    ∀ r ∈ rows, checkBadChain r.initial r.tail = true := by
  intro r hr
  change r ∈ [row00, row01, row02, row03, row04, row05, row06, row07, row08] at hr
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
end Agent104.DFASafety.NativeSamples.Negative062
