import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Negative030
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved negative index 667. -/
def row00 : NegativeWitness := ⟨⟨[3, 16], some 8⟩, [⟨[7, 12], some 18⟩, ⟨[15, 5], some 18⟩, ⟨[6, 11, 14], none⟩, ⟨[13, 3, 10], none⟩, ⟨[4, 7, 4], some 2⟩]⟩

theorem row00_checked :
    checkBadChain row00.initial row00.tail = true := by
  decide +kernel

/-- Saved negative index 668. -/
def row01 : NegativeWitness := ⟨⟨[3, 16], some 10⟩, [⟨[7, 13], some 2⟩, ⟨[15, 6], some 6⟩, ⟨[6, 12, 12], none⟩, ⟨[13, 5, 6], none⟩, ⟨[4, 9, 11], some 12⟩, ⟨[9, 9, 3], some 6⟩]⟩

theorem row01_checked :
    checkBadChain row01.initial row01.tail = true := by
  decide +kernel

/-- Saved negative index 669. -/
def row02 : NegativeWitness := ⟨⟨[3, 16], none⟩, [⟨[7, 13], none⟩, ⟨[15, 7], none⟩, ⟨[6, 13], some 14⟩, ⟨[13, 7], some 10⟩, ⟨[4, 11, 8], none⟩, ⟨[9, 2, 17], none⟩, ⟨[18, 5, 15], none⟩, ⟨[9, 14, 11], some 12⟩, ⟨[10, 4, 7, 5], none⟩, ⟨[1, 5, 11, 12], some 10⟩, ⟨[2, 11, 3, 6], some 2⟩, ⟨[5, 2, 7, 12], some 4⟩, ⟨[10, 4, 15, 4], some 10⟩, ⟨[1, 5, 10, 10, 5], none⟩, ⟨[2, 11, 1, 1, 11], none⟩, ⟨[5, 2, 3, 3, 3], none⟩]⟩

theorem row02_checked :
    checkBadChain row02.initial row02.tail = true := by
  decide +kernel

/-- Saved negative index 670. -/
def row03 : NegativeWitness := ⟨⟨[3, 17], some 0⟩, [⟨[7, 14], some 2⟩, ⟨[15, 8], some 6⟩, ⟨[6, 14, 14], none⟩, ⟨[13, 9, 10], none⟩, ⟨[4, 4, 1], some 2⟩]⟩

theorem row03_checked :
    checkBadChain row03.initial row03.tail = true := by
  decide +kernel

/-- Saved negative index 671. -/
def row04 : NegativeWitness := ⟨⟨[3, 17], some 8⟩, [⟨[7, 14], some 18⟩, ⟨[15, 9], some 18⟩, ⟨[6, 6, 9], none⟩]⟩

theorem row04_checked :
    checkBadChain row04.initial row04.tail = true := by
  decide +kernel

/-- Saved negative index 672. -/
def row05 : NegativeWitness := ⟨⟨[3, 17], none⟩, [⟨[7, 15], none⟩, ⟨[15, 11], none⟩, ⟨[6, 8], some 4⟩]⟩

theorem row05_checked :
    checkBadChain row05.initial row05.tail = true := by
  decide +kernel

/-- Saved negative index 673. -/
def row06 : NegativeWitness := ⟨⟨[3, 18], some 2⟩, [⟨[7, 16], some 6⟩, ⟨[15, 12], some 14⟩, ⟨[6, 9, 8], none⟩]⟩

theorem row06_checked :
    checkBadChain row06.initial row06.tail = true := by
  decide +kernel

/-- Saved negative index 674. -/
def row07 : NegativeWitness := ⟨⟨[3, 18], some 6⟩, [⟨[7, 16], some 14⟩, ⟨[15, 13], some 10⟩, ⟨[6, 10, 5], none⟩, ⟨[13, 0, 11], none⟩, ⟨[4, 4, 2], some 4⟩]⟩

theorem row07_checked :
    checkBadChain row07.initial row07.tail = true := by
  decide +kernel

/-- Saved negative index 675. -/
def row08 : NegativeWitness := ⟨⟨[3, 18], some 8⟩, [⟨[7, 16], some 18⟩, ⟨[15, 13], some 18⟩, ⟨[6, 10, 13], none⟩, ⟨[13, 1, 8], none⟩, ⟨[4, 5, 9], some 16⟩, ⟨[8, 11, 9], some 12⟩, ⟨[17, 3, 0], some 6⟩, ⟨[8, 11, 3, 6], none⟩, ⟨[17, 2, 7, 12], none⟩, ⟨[8, 10, 9, 10], some 6⟩, ⟨[17, 1, 0, 1], some 14⟩, ⟨[8, 9, 1, 1, 6], none⟩]⟩

theorem row08_checked :
    checkBadChain row08.initial row08.tail = true := by
  decide +kernel

/-- Saved negative index 676. -/
def row09 : NegativeWitness := ⟨⟨[3, 18], some 10⟩, [⟨[7, 17], some 2⟩, ⟨[15, 14], some 6⟩, ⟨[6, 11, 11], none⟩, ⟨[13, 3, 4], none⟩, ⟨[4, 7, 7], some 8⟩]⟩

theorem row09_checked :
    checkBadChain row09.initial row09.tail = true := by
  decide +kernel

/-- Saved negative index 677. -/
def row10 : NegativeWitness := ⟨⟨[3, 18], some 16⟩, [⟨[7, 17], some 14⟩, ⟨[15, 15], some 10⟩, ⟨[6, 12, 7], none⟩, ⟨[13, 4, 15], none⟩, ⟨[4, 8, 10], some 12⟩, ⟨[8, 17, 1], some 6⟩, ⟨[17, 14, 3], some 12⟩, ⟨[8, 13, 8, 6], none⟩, ⟨[17, 6, 17, 12], none⟩, ⟨[8, 14, 14, 11], some 6⟩, ⟨[17, 9, 10, 3], some 14⟩, ⟨[8, 8, 1, 4, 8], none⟩]⟩

theorem row10_checked :
    checkBadChain row10.initial row10.tail = true := by
  decide +kernel

/-- Saved negative index 678. -/
def row11 : NegativeWitness := ⟨⟨[3, 18], some 18⟩, [⟨[7, 17], some 18⟩, ⟨[15, 15], some 18⟩, ⟨[6, 12, 15], none⟩, ⟨[13, 5, 12], none⟩, ⟨[4, 9, 8], some 6⟩]⟩

theorem row11_checked :
    checkBadChain row11.initial row11.tail = true := by
  decide +kernel

def rows : List NegativeWitness := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11]

def savedWords : List Word := [⟨[3, 16], some 8⟩, ⟨[3, 16], some 10⟩, ⟨[3, 16], none⟩, ⟨[3, 17], some 0⟩, ⟨[3, 17], some 8⟩, ⟨[3, 17], none⟩, ⟨[3, 18], some 2⟩, ⟨[3, 18], some 6⟩, ⟨[3, 18], some 8⟩, ⟨[3, 18], some 10⟩, ⟨[3, 18], some 16⟩, ⟨[3, 18], some 18⟩]

theorem rows_checked :
    ∀ r ∈ rows, checkBadChain r.initial r.tail = true := by
  intro r hr
  change r ∈ [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11] at hr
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
end Agent104.DFASafety.NativeSamples.Negative030
