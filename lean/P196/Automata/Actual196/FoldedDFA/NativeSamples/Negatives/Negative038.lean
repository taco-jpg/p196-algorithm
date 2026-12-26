import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Negative038
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved negative index 834. -/
def row00 : NegativeWitness := ⟨⟨[4, 16], some 6⟩, [⟨[9, 12], some 14⟩, ⟨[10, 2, 8], none⟩, ⟨[1, 3, 10], some 16⟩, ⟨[2, 7, 1], some 14⟩, ⟨[4, 14, 3], some 8⟩, ⟨[9, 8, 7], some 16⟩, ⟨[18, 16, 15], some 12⟩, ⟨[9, 16, 13, 9], none⟩, ⟨[10, 6, 11, 4], some 0⟩, ⟨[1, 7, 8, 6, 4], none⟩]⟩

theorem row00_checked :
    checkBadChain row00.initial row00.tail = true := by
  decide +kernel

/-- Saved negative index 835. -/
def row01 : NegativeWitness := ⟨⟨[4, 16], some 10⟩, [⟨[9, 13], some 2⟩, ⟨[10, 3, 6], none⟩, ⟨[1, 4, 9], some 12⟩, ⟨[2, 9, 9], some 4⟩]⟩

theorem row01_checked :
    checkBadChain row01.initial row01.tail = true := by
  decide +kernel

/-- Saved negative index 836. -/
def row02 : NegativeWitness := ⟨⟨[4, 16], some 14⟩, [⟨[9, 13], some 10⟩, ⟨[10, 3, 5], none⟩, ⟨[1, 4, 8], some 10⟩, ⟨[2, 8, 17], some 0⟩, ⟨[4, 17, 14], some 2⟩, ⟨[9, 15, 9], some 6⟩, ⟨[10, 5, 5, 16], none⟩, ⟨[1, 6, 10, 12], some 14⟩, ⟨[2, 13, 1, 6], some 10⟩, ⟨[5, 6, 3, 13], some 0⟩, ⟨[10, 12, 7, 6], some 2⟩, ⟨[1, 4, 10, 13, 8], none⟩, ⟨[2, 9, 1, 7, 17], none⟩, ⟨[4, 18, 2, 15, 15], none⟩, ⟨[9, 16, 6, 11, 12], none⟩, ⟨[10, 6, 13, 8, 5], some 6⟩, ⟨[1, 7, 10, 12, 13, 11], none⟩, ⟨[2, 15, 1, 6, 8, 4], none⟩, ⟨[5, 10, 3, 12, 16, 8], none⟩, ⟨[11, 0, 8, 5, 13, 17], none⟩, ⟨[2, 2, 8, 13, 9, 12], some 16⟩, ⟨[4, 4, 17, 7, 0, 6], some 14⟩, ⟨[8, 9, 14, 15, 0, 13], some 8⟩, ⟨[17, 9, 9, 11, 2, 6], some 18⟩, ⟨[8, 8, 0, 2, 4, 8, 15], none⟩, ⟨[16, 16, 0, 4, 8, 17, 11], none⟩, ⟨[7, 14, 7, 4, 12, 16, 10], some 4⟩, ⟨[15, 8, 15, 9, 5, 14, 1], some 10⟩, ⟨[6, 14, 14, 5, 15, 10, 6, 2], none⟩, ⟨[13, 9, 9, 12, 11, 1, 13, 4], none⟩, ⟨[4, 4, 0, 3, 5, 3, 5, 8], some 8⟩]⟩

theorem row02_checked :
    checkBadChain row02.initial row02.tail = true := by
  decide +kernel

/-- Saved negative index 837. -/
def row03 : NegativeWitness := ⟨⟨[4, 16], some 18⟩, [⟨[9, 13], some 18⟩, ⟨[10, 3, 13], none⟩, ⟨[1, 4, 7], some 8⟩]⟩

theorem row03_checked :
    checkBadChain row03.initial row03.tail = true := by
  decide +kernel

/-- Saved negative index 838. -/
def row04 : NegativeWitness := ⟨⟨[4, 16], none⟩, [⟨[9, 13], none⟩, ⟨[10, 3], some 8⟩, ⟨[1, 4, 11], none⟩, ⟨[2, 9, 3], none⟩]⟩

theorem row04_checked :
    checkBadChain row04.initial row04.tail = true := by
  decide +kernel

/-- Saved negative index 839. -/
def row05 : NegativeWitness := ⟨⟨[4, 17], some 0⟩, [⟨[9, 14], some 2⟩, ⟨[10, 4, 7], none⟩, ⟨[1, 5, 11], some 14⟩, ⟨[2, 11, 3], some 10⟩, ⟨[5, 2, 8], some 0⟩]⟩

theorem row05_checked :
    checkBadChain row05.initial row05.tail = true := by
  decide +kernel

/-- Saved negative index 840. -/
def row06 : NegativeWitness := ⟨⟨[4, 17], some 2⟩, [⟨[9, 14], some 6⟩, ⟨[10, 4, 11], none⟩, ⟨[1, 5, 6], some 4⟩]⟩

theorem row06_checked :
    checkBadChain row06.initial row06.tail = true := by
  decide +kernel

/-- Saved negative index 841. -/
def row07 : NegativeWitness := ⟨⟨[4, 17], some 10⟩, [⟨[9, 15], some 2⟩, ⟨[10, 5, 8], none⟩, ⟨[1, 6, 13], some 16⟩, ⟨[2, 13, 7], some 14⟩, ⟨[5, 6, 16], some 8⟩, ⟨[10, 13, 12], some 18⟩, ⟨[1, 5, 7, 12], none⟩, ⟨[2, 10, 15, 5], none⟩, ⟨[5, 1, 11, 11], none⟩, ⟨[10, 3, 3, 4], none⟩, ⟨[1, 4, 6, 7], some 8⟩]⟩

theorem row07_checked :
    checkBadChain row07.initial row07.tail = true := by
  decide +kernel

/-- Saved negative index 842. -/
def row08 : NegativeWitness := ⟨⟨[4, 17], some 16⟩, [⟨[9, 15], some 14⟩, ⟨[10, 5, 11], none⟩, ⟨[1, 6, 7], some 4⟩]⟩

theorem row08_checked :
    checkBadChain row08.initial row08.tail = true := by
  decide +kernel

/-- Saved negative index 843. -/
def row09 : NegativeWitness := ⟨⟨[4, 17], some 18⟩, [⟨[9, 15], some 18⟩, ⟨[10, 5, 15], none⟩, ⟨[1, 6, 11], some 12⟩, ⟨[2, 13, 3], some 6⟩, ⟨[5, 6, 7], some 12⟩, ⟨[10, 12, 15], some 4⟩, ⟨[1, 4, 9, 10], none⟩, ⟨[2, 9, 9, 1], none⟩]⟩

theorem row09_checked :
    checkBadChain row09.initial row09.tail = true := by
  decide +kernel

/-- Saved negative index 844. -/
def row10 : NegativeWitness := ⟨⟨[4, 17], none⟩, [⟨[9, 15], none⟩, ⟨[10, 5], some 12⟩, ⟨[1, 6, 8], none⟩]⟩

theorem row10_checked :
    checkBadChain row10.initial row10.tail = true := by
  decide +kernel

def rows : List NegativeWitness := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10]

def savedWords : List Word := [⟨[4, 16], some 6⟩, ⟨[4, 16], some 10⟩, ⟨[4, 16], some 14⟩, ⟨[4, 16], some 18⟩, ⟨[4, 16], none⟩, ⟨[4, 17], some 0⟩, ⟨[4, 17], some 2⟩, ⟨[4, 17], some 10⟩, ⟨[4, 17], some 16⟩, ⟨[4, 17], some 18⟩, ⟨[4, 17], none⟩]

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
end Agent104.DFASafety.NativeSamples.Negative038
