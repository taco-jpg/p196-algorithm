import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Negative005
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved negative index 115. -/
def row00 : NegativeWitness := ⟨⟨[1, 16], some 0⟩, [⟨[3, 12], some 2⟩, ⟨[7, 4], some 6⟩]⟩

theorem row00_checked :
    checkBadChain row00.initial row00.tail = true := by
  decide +kernel

/-- Saved negative index 116. -/
def row01 : NegativeWitness := ⟨⟨[1, 16], some 4⟩, [⟨[3, 12], some 10⟩, ⟨[7, 5], some 2⟩]⟩

theorem row01_checked :
    checkBadChain row01.initial row01.tail = true := by
  decide +kernel

/-- Saved negative index 117. -/
def row02 : NegativeWitness := ⟨⟨[1, 16], some 6⟩, [⟨[3, 12], some 14⟩, ⟨[7, 5], some 10⟩, ⟨[14, 11], some 0⟩, ⟨[5, 7, 2], none⟩]⟩

theorem row02_checked :
    checkBadChain row02.initial row02.tail = true := by
  decide +kernel

/-- Saved negative index 118. -/
def row03 : NegativeWitness := ⟨⟨[1, 16], some 8⟩, [⟨[3, 12], some 18⟩, ⟨[7, 5], some 18⟩, ⟨[14, 11], some 16⟩, ⟨[5, 7, 9], none⟩]⟩

theorem row03_checked :
    checkBadChain row03.initial row03.tail = true := by
  decide +kernel

/-- Saved negative index 119. -/
def row04 : NegativeWitness := ⟨⟨[1, 16], some 10⟩, [⟨[3, 13], some 2⟩, ⟨[7, 6], some 6⟩]⟩

theorem row04_checked :
    checkBadChain row04.initial row04.tail = true := by
  decide +kernel

/-- Saved negative index 120. -/
def row05 : NegativeWitness := ⟨⟨[1, 16], some 12⟩, [⟨[3, 13], some 6⟩, ⟨[7, 6], some 14⟩, ⟨[14, 13], some 8⟩, ⟨[5, 9, 12], none⟩, ⟨[11, 9, 5], none⟩, ⟨[2, 1, 15], some 10⟩, ⟨[4, 3, 11], some 2⟩, ⟨[8, 7, 2], some 6⟩]⟩

theorem row05_checked :
    checkBadChain row05.initial row05.tail = true := by
  decide +kernel

/-- Saved negative index 121. -/
def row06 : NegativeWitness := ⟨⟨[1, 16], some 14⟩, [⟨[3, 13], some 10⟩, ⟨[7, 7], some 2⟩]⟩

theorem row06_checked :
    checkBadChain row06.initial row06.tail = true := by
  decide +kernel

/-- Saved negative index 122. -/
def row07 : NegativeWitness := ⟨⟨[1, 16], some 16⟩, [⟨[3, 13], some 14⟩, ⟨[7, 7], some 10⟩, ⟨[14, 15], some 0⟩, ⟨[5, 11, 6], none⟩, ⟨[11, 2, 13], none⟩, ⟨[2, 4, 6], some 8⟩]⟩

theorem row07_checked :
    checkBadChain row07.initial row07.tail = true := by
  decide +kernel

/-- Saved negative index 123. -/
def row08 : NegativeWitness := ⟨⟨[1, 16], some 18⟩, [⟨[3, 13], some 18⟩, ⟨[7, 7], some 18⟩, ⟨[14, 15], some 16⟩, ⟨[5, 11, 13], none⟩, ⟨[11, 3, 8], none⟩, ⟨[2, 5, 11], some 16⟩, ⟨[4, 11, 3], some 14⟩, ⟨[9, 2, 8], some 8⟩]⟩

theorem row08_checked :
    checkBadChain row08.initial row08.tail = true := by
  decide +kernel

/-- Saved negative index 124. -/
def row09 : NegativeWitness := ⟨⟨[1, 16], none⟩, [⟨[3, 13], none⟩, ⟨[7, 7], none⟩]⟩

theorem row09_checked :
    checkBadChain row09.initial row09.tail = true := by
  decide +kernel

/-- Saved negative index 125. -/
def row10 : NegativeWitness := ⟨⟨[1, 17], some 2⟩, [⟨[3, 14], some 6⟩, ⟨[7, 8], some 14⟩, ⟨[14, 17], some 8⟩, ⟨[5, 13, 16], none⟩, ⟨[11, 7, 14], none⟩, ⟨[2, 9, 12], some 10⟩, ⟨[5, 9, 5], some 2⟩]⟩

theorem row10_checked :
    checkBadChain row10.initial row10.tail = true := by
  decide +kernel

/-- Saved negative index 126. -/
def row11 : NegativeWitness := ⟨⟨[1, 17], some 8⟩, [⟨[3, 14], some 18⟩, ⟨[7, 9], some 18⟩, ⟨[15, 9], some 16⟩, ⟨[6, 6, 7], none⟩]⟩

theorem row11_checked :
    checkBadChain row11.initial row11.tail = true := by
  decide +kernel

/-- Saved negative index 127. -/
def row12 : NegativeWitness := ⟨⟨[1, 17], some 10⟩, [⟨[3, 15], some 2⟩, ⟨[7, 10], some 6⟩, ⟨[15, 0], some 14⟩, ⟨[6, 6, 5], none⟩]⟩

theorem row12_checked :
    checkBadChain row12.initial row12.tail = true := by
  decide +kernel

/-- Saved negative index 128. -/
def row13 : NegativeWitness := ⟨⟨[1, 17], some 12⟩, [⟨[3, 15], some 6⟩, ⟨[7, 10], some 14⟩, ⟨[15, 1], some 10⟩, ⟨[6, 7, 2], none⟩]⟩

theorem row13_checked :
    checkBadChain row13.initial row13.tail = true := by
  decide +kernel

/-- Saved negative index 129. -/
def row14 : NegativeWitness := ⟨⟨[1, 17], some 14⟩, [⟨[3, 15], some 10⟩, ⟨[7, 11], some 2⟩, ⟨[15, 2], some 6⟩, ⟨[6, 8, 8], none⟩]⟩

theorem row14_checked :
    checkBadChain row14.initial row14.tail = true := by
  decide +kernel

/-- Saved negative index 130. -/
def row15 : NegativeWitness := ⟨⟨[1, 17], some 16⟩, [⟨[3, 15], some 14⟩, ⟨[7, 11], some 10⟩, ⟨[15, 3], some 2⟩, ⟨[6, 9, 5], none⟩]⟩

theorem row15_checked :
    checkBadChain row15.initial row15.tail = true := by
  decide +kernel

def rows : List NegativeWitness := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15]

def savedWords : List Word := [⟨[1, 16], some 0⟩, ⟨[1, 16], some 4⟩, ⟨[1, 16], some 6⟩, ⟨[1, 16], some 8⟩, ⟨[1, 16], some 10⟩, ⟨[1, 16], some 12⟩, ⟨[1, 16], some 14⟩, ⟨[1, 16], some 16⟩, ⟨[1, 16], some 18⟩, ⟨[1, 16], none⟩, ⟨[1, 17], some 2⟩, ⟨[1, 17], some 8⟩, ⟨[1, 17], some 10⟩, ⟨[1, 17], some 12⟩, ⟨[1, 17], some 14⟩, ⟨[1, 17], some 16⟩]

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
end Agent104.DFASafety.NativeSamples.Negative005
