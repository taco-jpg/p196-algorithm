import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core
import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.Checks

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Negative004
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved negative index 93. -/
def row00 : NegativeWitness := ⟨⟨[1, 13], some 14⟩, [⟨[3, 7], some 10⟩, ⟨[6, 15], some 0⟩, ⟨[13, 10], some 2⟩, ⟨[4, 5, 3], none⟩]⟩

theorem row00_checked :
    checkBadChain row00.initial row00.tail = true := by
  decide +kernel

/-- Saved negative index 94. -/
def row01 : NegativeWitness := ⟨⟨[1, 13], some 16⟩, [⟨[3, 7], some 14⟩, ⟨[6, 15], some 8⟩, ⟨[13, 10], some 18⟩, ⟨[4, 5, 10], none⟩, ⟨[8, 11, 1], none⟩, ⟨[17, 2, 3], none⟩, ⟨[8, 10, 5], some 6⟩, ⟨[17, 0, 11], some 12⟩, ⟨[8, 8, 2, 5], none⟩]⟩

theorem row01_checked :
    checkBadChain row01.initial row01.tail = true := by
  decide +kernel

/-- Saved negative index 95. -/
def row02 : NegativeWitness := ⟨⟨[1, 13], some 18⟩, [⟨[3, 7], some 18⟩, ⟨[6, 15], some 16⟩, ⟨[13, 11], some 14⟩, ⟨[4, 6, 7], none⟩]⟩

theorem row02_checked :
    checkBadChain row02.initial row02.tail = true := by
  decide +kernel

/-- Saved negative index 96. -/
def row03 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨159, by decide⟩

theorem row03_checked :
    checkBadChain row03.initial row03.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨159, by decide⟩

/-- Saved negative index 97. -/
def row04 : NegativeWitness := ⟨⟨[1, 14], some 0⟩, [⟨[3, 8], some 2⟩]⟩

theorem row04_checked :
    checkBadChain row04.initial row04.tail = true := by
  decide +kernel

/-- Saved negative index 98. -/
def row05 : NegativeWitness := ⟨⟨[1, 14], some 2⟩, [⟨[3, 8], some 6⟩]⟩

theorem row05_checked :
    checkBadChain row05.initial row05.tail = true := by
  decide +kernel

/-- Saved negative index 99. -/
def row06 : NegativeWitness := ⟨⟨[1, 14], some 8⟩, [⟨[3, 8], some 18⟩, ⟨[6, 17], some 16⟩, ⟨[13, 15], some 14⟩, ⟨[4, 10, 11], none⟩, ⟨[9, 1, 4], none⟩]⟩

theorem row06_checked :
    checkBadChain row06.initial row06.tail = true := by
  decide +kernel

/-- Saved negative index 100. -/
def row07 : NegativeWitness := ⟨⟨[1, 14], some 10⟩, [⟨[3, 9], some 2⟩]⟩

theorem row07_checked :
    checkBadChain row07.initial row07.tail = true := by
  decide +kernel

/-- Saved negative index 101. -/
def row08 : NegativeWitness := ⟨⟨[1, 14], some 12⟩, [⟨[3, 9], some 6⟩]⟩

theorem row08_checked :
    checkBadChain row08.initial row08.tail = true := by
  decide +kernel

/-- Saved negative index 102. -/
def row09 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨79, by decide⟩

theorem row09_checked :
    checkBadChain row09.initial row09.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨79, by decide⟩

/-- Saved negative index 103. -/
def row10 : NegativeWitness := ⟨⟨[1, 14], some 16⟩, [⟨[3, 9], some 14⟩, ⟨[7, 9], some 8⟩]⟩

theorem row10_checked :
    checkBadChain row10.initial row10.tail = true := by
  decide +kernel

/-- Saved negative index 104. -/
def row11 : NegativeWitness := ⟨⟨[1, 14], some 18⟩, [⟨[3, 9], some 18⟩, ⟨[7, 9], some 16⟩, ⟨[15, 9], some 12⟩, ⟨[6, 6, 3], none⟩]⟩

theorem row11_checked :
    checkBadChain row11.initial row11.tail = true := by
  decide +kernel

/-- Saved negative index 105. -/
def row12 : NegativeWitness := ⟨⟨[1, 14], none⟩, [⟨[3, 9], none⟩]⟩

theorem row12_checked :
    checkBadChain row12.initial row12.tail = true := by
  decide +kernel

/-- Saved negative index 106. -/
def row13 : NegativeWitness := ⟨⟨[1, 15], some 2⟩, [⟨[3, 10], some 6⟩, ⟨[7, 0], some 14⟩, ⟨[14, 1], some 8⟩, ⟨[5, 6, 9], none⟩]⟩

theorem row13_checked :
    checkBadChain row13.initial row13.tail = true := by
  decide +kernel

/-- Saved negative index 107. -/
def row14 : NegativeWitness := ⟨⟨[1, 15], some 4⟩, [⟨[3, 10], some 10⟩, ⟨[7, 1], some 2⟩]⟩

theorem row14_checked :
    checkBadChain row14.initial row14.tail = true := by
  decide +kernel

/-- Saved negative index 108. -/
def row15 : NegativeWitness := ⟨⟨[1, 15], some 6⟩, [⟨[3, 10], some 14⟩, ⟨[7, 1], some 10⟩, ⟨[14, 3], some 0⟩, ⟨[5, 8, 3], none⟩]⟩

theorem row15_checked :
    checkBadChain row15.initial row15.tail = true := by
  decide +kernel

/-- Saved negative index 109. -/
def row16 : NegativeWitness := ⟨⟨[1, 15], some 8⟩, [⟨[3, 10], some 18⟩, ⟨[7, 1], some 18⟩, ⟨[14, 3], some 16⟩, ⟨[5, 8, 10], none⟩, ⟨[10, 17, 1], none⟩, ⟨[1, 9, 9], some 2⟩]⟩

theorem row16_checked :
    checkBadChain row16.initial row16.tail = true := by
  decide +kernel

/-- Saved negative index 110. -/
def row17 : NegativeWitness := ⟨⟨[1, 15], some 10⟩, [⟨[3, 11], some 2⟩, ⟨[7, 2], some 6⟩]⟩

theorem row17_checked :
    checkBadChain row17.initial row17.tail = true := by
  decide +kernel

/-- Saved negative index 111. -/
def row18 : NegativeWitness := ⟨⟨[1, 15], some 14⟩, [⟨[3, 11], some 10⟩, ⟨[7, 3], some 2⟩]⟩

theorem row18_checked :
    checkBadChain row18.initial row18.tail = true := by
  decide +kernel

/-- Saved negative index 112. -/
def row19 : NegativeWitness := ⟨⟨[1, 15], some 16⟩, [⟨[3, 11], some 14⟩, ⟨[7, 3], some 10⟩, ⟨[14, 7], some 0⟩, ⟨[5, 12, 7], none⟩, ⟨[11, 4, 15], none⟩, ⟨[2, 6, 10], some 12⟩, ⟨[4, 13, 1], some 6⟩, ⟨[9, 6, 3], some 12⟩, ⟨[18, 12, 7], some 4⟩, ⟨[9, 12, 10, 11], none⟩, ⟨[10, 2, 4, 3], some 4⟩, ⟨[1, 3, 6, 7, 7], none⟩]⟩

theorem row19_checked :
    checkBadChain row19.initial row19.tail = true := by
  decide +kernel

/-- Saved negative index 113. -/
def row20 : NegativeWitness := ⟨⟨[1, 15], some 18⟩, [⟨[3, 11], some 18⟩, ⟨[7, 3], some 18⟩, ⟨[14, 7], some 16⟩, ⟨[5, 12, 14], none⟩, ⟨[11, 5, 10], none⟩, ⟨[2, 7, 6], some 2⟩]⟩

theorem row20_checked :
    checkBadChain row20.initial row20.tail = true := by
  decide +kernel

/-- Saved negative index 114. -/
def row21 : NegativeWitness := ⟨⟨[1, 15], none⟩, [⟨[3, 11], none⟩, ⟨[7, 3], none⟩]⟩

theorem row21_checked :
    checkBadChain row21.initial row21.tail = true := by
  decide +kernel

def rows : List NegativeWitness := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21]

def savedWords : List Word := [⟨[1, 13], some 14⟩, ⟨[1, 13], some 16⟩, ⟨[1, 13], some 18⟩, ⟨[1, 13], none⟩, ⟨[1, 14], some 0⟩, ⟨[1, 14], some 2⟩, ⟨[1, 14], some 8⟩, ⟨[1, 14], some 10⟩, ⟨[1, 14], some 12⟩, ⟨[1, 14], some 14⟩, ⟨[1, 14], some 16⟩, ⟨[1, 14], some 18⟩, ⟨[1, 14], none⟩, ⟨[1, 15], some 2⟩, ⟨[1, 15], some 4⟩, ⟨[1, 15], some 6⟩, ⟨[1, 15], some 8⟩, ⟨[1, 15], some 10⟩, ⟨[1, 15], some 14⟩, ⟨[1, 15], some 16⟩, ⟨[1, 15], some 18⟩, ⟨[1, 15], none⟩]

theorem rows_checked :
    ∀ r ∈ rows, checkBadChain r.initial r.tail = true := by
  intro r hr
  change r ∈ [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21] at hr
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
end Agent104.DFASafety.NativeSamples.Negative004
