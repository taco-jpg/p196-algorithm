import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core
import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.Checks

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Negative050
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved negative index 1105. -/
def row00 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨61, by decide⟩

theorem row00_checked :
    checkBadChain row00.initial row00.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨61, by decide⟩

/-- Saved negative index 1106. -/
def row01 : NegativeWitness := ⟨⟨[6, 12], some 2⟩, [⟨[13, 4], some 6⟩, ⟨[4, 8, 10], none⟩, ⟨[8, 17, 1], none⟩, ⟨[17, 14, 3], none⟩, ⟨[8, 13, 8], some 6⟩, ⟨[17, 6, 17], some 12⟩, ⟨[8, 14, 14, 11], none⟩, ⟨[17, 9, 10, 4], none⟩, ⟨[8, 8, 1, 5], some 8⟩]⟩

theorem row01_checked :
    checkBadChain row01.initial row01.tail = true := by
  decide +kernel

/-- Saved negative index 1107. -/
def row02 : NegativeWitness := ⟨⟨[6, 12], some 6⟩, [⟨[13, 4], some 14⟩, ⟨[4, 8, 9], none⟩]⟩

theorem row02_checked :
    checkBadChain row02.initial row02.tail = true := by
  decide +kernel

/-- Saved negative index 1108. -/
def row03 : NegativeWitness := ⟨⟨[6, 12], some 10⟩, [⟨[13, 5], some 2⟩, ⟨[4, 9, 7], none⟩]⟩

theorem row03_checked :
    checkBadChain row03.initial row03.tail = true := by
  decide +kernel

/-- Saved negative index 1109. -/
def row04 : NegativeWitness := ⟨⟨[6, 12], some 16⟩, [⟨[13, 5], some 14⟩, ⟨[4, 9, 10], none⟩, ⟨[9, 9, 1], none⟩]⟩

theorem row04_checked :
    checkBadChain row04.initial row04.tail = true := by
  decide +kernel

/-- Saved negative index 1110. -/
def row05 : NegativeWitness := ⟨⟨[6, 12], some 18⟩, [⟨[13, 5], some 18⟩, ⟨[4, 9, 14], none⟩, ⟨[9, 9, 9], none⟩]⟩

theorem row05_checked :
    checkBadChain row05.initial row05.tail = true := by
  decide +kernel

/-- Saved negative index 1111. -/
def row06 : NegativeWitness := ⟨⟨[6, 12], none⟩, [⟨[13, 5], none⟩, ⟨[4, 9], some 10⟩, ⟨[9, 9], some 0⟩]⟩

theorem row06_checked :
    checkBadChain row06.initial row06.tail = true := by
  decide +kernel

/-- Saved negative index 1112. -/
def row07 : NegativeWitness := ⟨⟨[6, 13], some 0⟩, [⟨[13, 6], some 2⟩, ⟨[4, 10, 8], none⟩, ⟨[9, 0, 17], none⟩, ⟨[18, 1, 15], none⟩, ⟨[9, 10, 7], some 12⟩, ⟨[10, 0, 8, 10], none⟩, ⟨[1, 1, 8, 9], some 2⟩]⟩

theorem row07_checked :
    checkBadChain row07.initial row07.tail = true := by
  decide +kernel

/-- Saved negative index 1113. -/
def row08 : NegativeWitness := ⟨⟨[6, 13], some 2⟩, [⟨[13, 6], some 6⟩, ⟨[4, 10, 12], none⟩, ⟨[9, 1, 6], none⟩]⟩

theorem row08_checked :
    checkBadChain row08.initial row08.tail = true := by
  decide +kernel

/-- Saved negative index 1114. -/
def row09 : NegativeWitness := ⟨⟨[6, 13], some 6⟩, [⟨[13, 6], some 14⟩, ⟨[4, 10, 11], none⟩, ⟨[9, 1, 4], none⟩]⟩

theorem row09_checked :
    checkBadChain row09.initial row09.tail = true := by
  decide +kernel

/-- Saved negative index 1115. -/
def row10 : NegativeWitness := ⟨⟨[6, 13], some 8⟩, [⟨[13, 6], some 18⟩, ⟨[4, 10, 15], none⟩, ⟨[9, 1, 12], none⟩, ⟨[18, 3, 5], none⟩, ⟨[9, 12, 8], some 10⟩, ⟨[10, 2, 11, 9], none⟩, ⟨[1, 3, 4, 2], some 0⟩]⟩

theorem row10_checked :
    checkBadChain row10.initial row10.tail = true := by
  decide +kernel

/-- Saved negative index 1116. -/
def row11 : NegativeWitness := ⟨⟨[6, 13], some 10⟩, [⟨[13, 7], some 2⟩, ⟨[4, 11, 9], none⟩, ⟨[9, 3, 0], none⟩]⟩

theorem row11_checked :
    checkBadChain row11.initial row11.tail = true := by
  decide +kernel

/-- Saved negative index 1117. -/
def row12 : NegativeWitness := ⟨⟨[6, 13], some 12⟩, [⟨[13, 7], some 6⟩, ⟨[4, 11, 13], none⟩, ⟨[9, 3, 8], none⟩]⟩

theorem row12_checked :
    checkBadChain row12.initial row12.tail = true := by
  decide +kernel

/-- Saved negative index 1118. -/
def row13 : NegativeWitness := ⟨⟨[6, 13], some 16⟩, [⟨[13, 7], some 14⟩, ⟨[4, 11, 12], none⟩, ⟨[9, 3, 6], none⟩]⟩

theorem row13_checked :
    checkBadChain row13.initial row13.tail = true := by
  decide +kernel

/-- Saved negative index 1119. -/
def row14 : NegativeWitness := ⟨⟨[6, 14], some 2⟩, [⟨[13, 8], some 6⟩, ⟨[4, 12, 14], none⟩, ⟨[9, 5, 10], none⟩, ⟨[18, 11, 1], none⟩, ⟨[9, 11, 3], some 2⟩, ⟨[10, 1, 5, 5], none⟩, ⟨[1, 2, 6, 10], some 10⟩, ⟨[2, 4, 13, 1], some 2⟩, ⟨[4, 9, 6, 3], some 4⟩]⟩

theorem row14_checked :
    checkBadChain row14.initial row14.tail = true := by
  decide +kernel

/-- Saved negative index 1120. -/
def row15 : NegativeWitness := ⟨⟨[6, 14], some 8⟩, [⟨[13, 8], some 18⟩, ⟨[4, 12, 17], none⟩, ⟨[9, 5, 16], none⟩, ⟨[18, 11, 13], none⟩, ⟨[9, 11, 6], some 8⟩, ⟨[10, 1, 8, 14], none⟩, ⟨[1, 2, 9, 13], some 10⟩, ⟨[2, 5, 9, 7], some 2⟩]⟩

theorem row15_checked :
    checkBadChain row15.initial row15.tail = true := by
  decide +kernel

/-- Saved negative index 1121. -/
def row16 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨76, by decide⟩

theorem row16_checked :
    checkBadChain row16.initial row16.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨76, by decide⟩

/-- Saved negative index 1122. -/
def row17 : NegativeWitness := ⟨⟨[6, 14], some 18⟩, [⟨[13, 9], some 18⟩, ⟨[4, 4, 9], none⟩]⟩

theorem row17_checked :
    checkBadChain row17.initial row17.tail = true := by
  decide +kernel

/-- Saved negative index 1123. -/
def row18 : NegativeWitness := ⟨⟨[6, 14], none⟩, [⟨[13, 9], none⟩, ⟨[4, 4], some 0⟩]⟩

theorem row18_checked :
    checkBadChain row18.initial row18.tail = true := by
  decide +kernel

/-- Saved negative index 1124. -/
def row19 : NegativeWitness := ⟨⟨[6, 15], some 16⟩, [⟨[13, 11], some 14⟩, ⟨[4, 6, 7], none⟩]⟩

theorem row19_checked :
    checkBadChain row19.initial row19.tail = true := by
  decide +kernel

def rows : List NegativeWitness := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19]

def savedWords : List Word := [⟨[6, 11, 10], none⟩, ⟨[6, 12], some 2⟩, ⟨[6, 12], some 6⟩, ⟨[6, 12], some 10⟩, ⟨[6, 12], some 16⟩, ⟨[6, 12], some 18⟩, ⟨[6, 12], none⟩, ⟨[6, 13], some 0⟩, ⟨[6, 13], some 2⟩, ⟨[6, 13], some 6⟩, ⟨[6, 13], some 8⟩, ⟨[6, 13], some 10⟩, ⟨[6, 13], some 12⟩, ⟨[6, 13], some 16⟩, ⟨[6, 14], some 2⟩, ⟨[6, 14], some 8⟩, ⟨[6, 14], some 14⟩, ⟨[6, 14], some 18⟩, ⟨[6, 14], none⟩, ⟨[6, 15], some 16⟩]

theorem rows_checked :
    ∀ r ∈ rows, checkBadChain r.initial r.tail = true := by
  intro r hr
  change r ∈ [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19] at hr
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
end Agent104.DFASafety.NativeSamples.Negative050
