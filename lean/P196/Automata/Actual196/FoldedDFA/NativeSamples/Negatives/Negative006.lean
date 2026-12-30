import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Negative006
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved negative index 131. -/
def row00 : NegativeWitness := ⟨⟨[1, 17], some 18⟩, [⟨[3, 15], some 18⟩, ⟨[7, 11], some 18⟩, ⟨[15, 3], some 18⟩, ⟨[6, 9, 12], none⟩, ⟨[13, 9, 5], none⟩, ⟨[4, 3, 15], some 10⟩, ⟨[8, 7, 11], some 2⟩, ⟨[16, 15, 2], some 6⟩, ⟨[7, 13, 8, 8], none⟩, ⟨[15, 6, 17, 16], none⟩, ⟨[6, 12, 14, 15], some 14⟩, ⟨[13, 5, 10, 12], some 10⟩, ⟨[4, 9, 6, 4, 4], none⟩]⟩

theorem row00_checked :
    checkBadChain row00.initial row00.tail = true := by
  decide +kernel

/-- Saved negative index 132. -/
def row01 : NegativeWitness := ⟨⟨[1, 17], none⟩, [⟨[3, 15], none⟩, ⟨[7, 11], none⟩, ⟨[15, 3], none⟩, ⟨[6, 9], some 6⟩]⟩

theorem row01_checked :
    checkBadChain row01.initial row01.tail = true := by
  decide +kernel

/-- Saved negative index 133. -/
def row02 : NegativeWitness := ⟨⟨[1, 18], some 0⟩, [⟨[3, 16], some 2⟩, ⟨[7, 12], some 6⟩, ⟨[15, 4], some 14⟩, ⟨[6, 10, 9], none⟩, ⟨[13, 1, 0], none⟩, ⟨[4, 5, 1], some 0⟩]⟩

theorem row02_checked :
    checkBadChain row02.initial row02.tail = true := by
  decide +kernel

/-- Saved negative index 134. -/
def row03 : NegativeWitness := ⟨⟨[1, 18], some 2⟩, [⟨[3, 16], some 6⟩, ⟨[7, 12], some 14⟩, ⟨[15, 5], some 10⟩, ⟨[6, 11, 6], none⟩, ⟨[13, 2, 13], none⟩, ⟨[4, 6, 6], some 8⟩]⟩

theorem row03_checked :
    checkBadChain row03.initial row03.tail = true := by
  decide +kernel

/-- Saved negative index 135. -/
def row04 : NegativeWitness := ⟨⟨[1, 18], some 4⟩, [⟨[3, 16], some 10⟩, ⟨[7, 13], some 2⟩, ⟨[15, 6], some 6⟩, ⟨[6, 12, 12], none⟩, ⟨[13, 5, 6], none⟩, ⟨[4, 9, 11], some 12⟩, ⟨[9, 9, 3], some 6⟩]⟩

theorem row04_checked :
    checkBadChain row04.initial row04.tail = true := by
  decide +kernel

/-- Saved negative index 136. -/
def row05 : NegativeWitness := ⟨⟨[1, 18], some 6⟩, [⟨[3, 16], some 14⟩, ⟨[7, 13], some 10⟩, ⟨[15, 7], some 2⟩, ⟨[6, 13, 9], none⟩, ⟨[13, 7, 0], none⟩, ⟨[4, 11, 7], some 0⟩, ⟨[9, 2, 15], some 0⟩, ⟨[18, 5, 10], some 2⟩, ⟨[9, 14, 6, 3], none⟩, ⟨[10, 4, 11, 9], some 6⟩, ⟨[1, 5, 6, 1, 16], none⟩, ⟨[2, 10, 12, 3, 13], none⟩, ⟨[5, 1, 5, 8, 7], none⟩]⟩

theorem row05_checked :
    checkBadChain row05.initial row05.tail = true := by
  decide +kernel

/-- Saved negative index 137. -/
def row06 : NegativeWitness := ⟨⟨[1, 18], some 8⟩, [⟨[3, 16], some 18⟩, ⟨[7, 13], some 18⟩, ⟨[15, 7], some 18⟩, ⟨[6, 13, 16], none⟩, ⟨[13, 7, 14], none⟩, ⟨[4, 11, 12], some 10⟩, ⟨[9, 3, 6], some 2⟩]⟩

theorem row06_checked :
    checkBadChain row06.initial row06.tail = true := by
  decide +kernel

/-- Saved negative index 138. -/
def row07 : NegativeWitness := ⟨⟨[1, 18], some 10⟩, [⟨[3, 17], some 2⟩, ⟨[7, 14], some 6⟩, ⟨[15, 8], some 14⟩, ⟨[6, 14, 13], none⟩, ⟨[13, 9, 8], none⟩, ⟨[4, 3, 18], some 16⟩, ⟨[8, 7, 17], some 14⟩, ⟨[16, 15, 15], some 10⟩, ⟨[7, 13, 12, 7], none⟩, ⟨[15, 7, 5, 15], none⟩, ⟨[6, 13, 12, 11], some 12⟩, ⟨[13, 7, 6, 4], some 6⟩, ⟨[4, 11, 13, 10, 10], none⟩, ⟨[9, 3, 8, 2, 2], none⟩]⟩

theorem row07_checked :
    checkBadChain row07.initial row07.tail = true := by
  decide +kernel

/-- Saved negative index 139. -/
def row08 : NegativeWitness := ⟨⟨[1, 18], some 12⟩, [⟨[3, 17], some 6⟩, ⟨[7, 14], some 14⟩, ⟨[15, 9], some 10⟩, ⟨[6, 6, 1], none⟩]⟩

theorem row08_checked :
    checkBadChain row08.initial row08.tail = true := by
  decide +kernel

/-- Saved negative index 140. -/
def row09 : NegativeWitness := ⟨⟨[1, 18], some 14⟩, [⟨[3, 17], some 10⟩, ⟨[7, 15], some 2⟩, ⟨[15, 10], some 6⟩, ⟨[6, 7, 7], none⟩]⟩

theorem row09_checked :
    checkBadChain row09.initial row09.tail = true := by
  decide +kernel

/-- Saved negative index 141. -/
def row10 : NegativeWitness := ⟨⟨[1, 18], some 16⟩, [⟨[3, 17], some 14⟩, ⟨[7, 15], some 10⟩, ⟨[15, 11], some 2⟩, ⟨[6, 8, 4], none⟩]⟩

theorem row10_checked :
    checkBadChain row10.initial row10.tail = true := by
  decide +kernel

def rows : List NegativeWitness := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10]

def savedWords : List Word := [⟨[1, 17], some 18⟩, ⟨[1, 17], none⟩, ⟨[1, 18], some 0⟩, ⟨[1, 18], some 2⟩, ⟨[1, 18], some 4⟩, ⟨[1, 18], some 6⟩, ⟨[1, 18], some 8⟩, ⟨[1, 18], some 10⟩, ⟨[1, 18], some 12⟩, ⟨[1, 18], some 14⟩, ⟨[1, 18], some 16⟩]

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
end Agent104.DFASafety.NativeSamples.Negative006
