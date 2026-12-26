import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Negative051
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved negative index 1125. -/
def row00 : NegativeWitness := ⟨⟨[6, 15], none⟩, [⟨[13, 11], none⟩, ⟨[4, 6], some 4⟩]⟩

theorem row00_checked :
    checkBadChain row00.initial row00.tail = true := by
  decide +kernel

/-- Saved negative index 1126. -/
def row01 : NegativeWitness := ⟨⟨[6, 16], some 0⟩, [⟨[13, 12], some 2⟩, ⟨[4, 7, 5], none⟩]⟩

theorem row01_checked :
    checkBadChain row01.initial row01.tail = true := by
  decide +kernel

/-- Saved negative index 1127. -/
def row02 : NegativeWitness := ⟨⟨[6, 16], some 2⟩, [⟨[13, 12], some 6⟩, ⟨[4, 7, 9], none⟩]⟩

theorem row02_checked :
    checkBadChain row02.initial row02.tail = true := by
  decide +kernel

/-- Saved negative index 1128. -/
def row03 : NegativeWitness := ⟨⟨[6, 16], some 10⟩, [⟨[13, 13], some 2⟩, ⟨[4, 8, 6], none⟩]⟩

theorem row03_checked :
    checkBadChain row03.initial row03.tail = true := by
  decide +kernel

/-- Saved negative index 1129. -/
def row04 : NegativeWitness := ⟨⟨[6, 16], some 12⟩, [⟨[13, 13], some 6⟩, ⟨[4, 8, 10], none⟩, ⟨[8, 17, 1], none⟩, ⟨[17, 14, 3], none⟩, ⟨[8, 13, 8], some 6⟩, ⟨[17, 6, 17], some 12⟩, ⟨[8, 14, 14, 11], none⟩, ⟨[17, 9, 10, 4], none⟩, ⟨[8, 8, 1, 5], some 8⟩]⟩

theorem row04_checked :
    checkBadChain row04.initial row04.tail = true := by
  decide +kernel

/-- Saved negative index 1130. -/
def row05 : NegativeWitness := ⟨⟨[6, 16], some 16⟩, [⟨[13, 13], some 14⟩, ⟨[4, 8, 9], none⟩]⟩

theorem row05_checked :
    checkBadChain row05.initial row05.tail = true := by
  decide +kernel

/-- Saved negative index 1131. -/
def row06 : NegativeWitness := ⟨⟨[6, 16], some 18⟩, [⟨[13, 13], some 18⟩, ⟨[4, 8, 13], none⟩, ⟨[8, 17, 7], none⟩, ⟨[17, 14, 15], none⟩, ⟨[8, 13, 11], some 12⟩, ⟨[17, 7, 4], some 6⟩, ⟨[8, 15, 11, 10], none⟩, ⟨[17, 11, 4, 2], none⟩, ⟨[8, 10, 6, 6], some 4⟩, ⟨[17, 0, 13, 12], some 8⟩, ⟨[8, 8, 4, 7, 11], none⟩, ⟨[16, 16, 8, 15, 3], none⟩, ⟨[7, 14, 15, 14, 9], some 6⟩, ⟨[15, 9, 12, 9, 9], some 14⟩, ⟨[6, 6, 3, 3, 0, 5], none⟩]⟩

theorem row06_checked :
    checkBadChain row06.initial row06.tail = true := by
  decide +kernel

/-- Saved negative index 1132. -/
def row07 : NegativeWitness := ⟨⟨[6, 16], none⟩, [⟨[13, 13], none⟩, ⟨[4, 8], some 8⟩]⟩

theorem row07_checked :
    checkBadChain row07.initial row07.tail = true := by
  decide +kernel

/-- Saved negative index 1133. -/
def row08 : NegativeWitness := ⟨⟨[6, 17], some 0⟩, [⟨[13, 14], some 2⟩, ⟨[4, 9, 7], none⟩]⟩

theorem row08_checked :
    checkBadChain row08.initial row08.tail = true := by
  decide +kernel

/-- Saved negative index 1134. -/
def row09 : NegativeWitness := ⟨⟨[6, 17], some 10⟩, [⟨[13, 15], some 2⟩, ⟨[4, 10, 8], none⟩, ⟨[9, 0, 17], none⟩, ⟨[18, 1, 15], none⟩, ⟨[9, 10, 7], some 12⟩, ⟨[10, 0, 8, 10], none⟩, ⟨[1, 1, 8, 9], some 2⟩]⟩

theorem row09_checked :
    checkBadChain row09.initial row09.tail = true := by
  decide +kernel

/-- Saved negative index 1135. -/
def row10 : NegativeWitness := ⟨⟨[6, 17], some 16⟩, [⟨[13, 15], some 14⟩, ⟨[4, 10, 11], none⟩, ⟨[9, 1, 4], none⟩]⟩

theorem row10_checked :
    checkBadChain row10.initial row10.tail = true := by
  decide +kernel

/-- Saved negative index 1136. -/
def row11 : NegativeWitness := ⟨⟨[6, 17], none⟩, [⟨[13, 15], none⟩, ⟨[4, 10], some 12⟩, ⟨[9, 1], some 6⟩]⟩

theorem row11_checked :
    checkBadChain row11.initial row11.tail = true := by
  decide +kernel

/-- Saved negative index 1137. -/
def row12 : NegativeWitness := ⟨⟨[6, 18], some 0⟩, [⟨[13, 16], some 2⟩, ⟨[4, 11, 9], none⟩, ⟨[9, 3, 0], none⟩]⟩

theorem row12_checked :
    checkBadChain row12.initial row12.tail = true := by
  decide +kernel

/-- Saved negative index 1138. -/
def row13 : NegativeWitness := ⟨⟨[6, 18], some 16⟩, [⟨[13, 17], some 14⟩, ⟨[4, 12, 13], none⟩, ⟨[9, 5, 8], none⟩]⟩

theorem row13_checked :
    checkBadChain row13.initial row13.tail = true := by
  decide +kernel

/-- Saved negative index 1139. -/
def row14 : NegativeWitness := ⟨⟨[6, 18], none⟩, [⟨[13, 17], none⟩, ⟨[4, 12], some 16⟩, ⟨[9, 5], some 14⟩, ⟨[18, 11], some 8⟩, ⟨[9, 11, 10], none⟩, ⟨[10, 1, 3], some 2⟩, ⟨[1, 2, 4, 5], none⟩]⟩

theorem row14_checked :
    checkBadChain row14.initial row14.tail = true := by
  decide +kernel

/-- Saved negative index 1140. -/
def row15 : NegativeWitness := ⟨⟨[6, 2], some 0⟩, []⟩

theorem row15_checked :
    checkBadChain row15.initial row15.tail = true := by
  decide +kernel

/-- Saved negative index 1141. -/
def row16 : NegativeWitness := ⟨⟨[6, 2], some 2⟩, []⟩

theorem row16_checked :
    checkBadChain row16.initial row16.tail = true := by
  decide +kernel

/-- Saved negative index 1142. -/
def row17 : NegativeWitness := ⟨⟨[6, 2], some 6⟩, []⟩

theorem row17_checked :
    checkBadChain row17.initial row17.tail = true := by
  decide +kernel

/-- Saved negative index 1143. -/
def row18 : NegativeWitness := ⟨⟨[6, 2], some 8⟩, []⟩

theorem row18_checked :
    checkBadChain row18.initial row18.tail = true := by
  decide +kernel

/-- Saved negative index 1144. -/
def row19 : NegativeWitness := ⟨⟨[6, 2], some 10⟩, [⟨[12, 5], some 0⟩, ⟨[3, 8, 5], none⟩]⟩

theorem row19_checked :
    checkBadChain row19.initial row19.tail = true := by
  decide +kernel

/-- Saved negative index 1145. -/
def row20 : NegativeWitness := ⟨⟨[6, 2], some 14⟩, [⟨[12, 5], some 8⟩, ⟨[3, 8, 13], none⟩, ⟨[6, 17, 7], none⟩, ⟨[13, 14, 15], none⟩, ⟨[4, 9, 11], some 12⟩, ⟨[9, 9, 3], some 6⟩]⟩

theorem row20_checked :
    checkBadChain row20.initial row20.tail = true := by
  decide +kernel

/-- Saved negative index 1146. -/
def row21 : NegativeWitness := ⟨⟨[6, 2], some 16⟩, [⟨[12, 5], some 12⟩, ⟨[3, 8, 8], none⟩]⟩

theorem row21_checked :
    checkBadChain row21.initial row21.tail = true := by
  decide +kernel

def rows : List NegativeWitness := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21]

def savedWords : List Word := [⟨[6, 15], none⟩, ⟨[6, 16], some 0⟩, ⟨[6, 16], some 2⟩, ⟨[6, 16], some 10⟩, ⟨[6, 16], some 12⟩, ⟨[6, 16], some 16⟩, ⟨[6, 16], some 18⟩, ⟨[6, 16], none⟩, ⟨[6, 17], some 0⟩, ⟨[6, 17], some 10⟩, ⟨[6, 17], some 16⟩, ⟨[6, 17], none⟩, ⟨[6, 18], some 0⟩, ⟨[6, 18], some 16⟩, ⟨[6, 18], none⟩, ⟨[6, 2], some 0⟩, ⟨[6, 2], some 2⟩, ⟨[6, 2], some 6⟩, ⟨[6, 2], some 8⟩, ⟨[6, 2], some 10⟩, ⟨[6, 2], some 14⟩, ⟨[6, 2], some 16⟩]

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
end Agent104.DFASafety.NativeSamples.Negative051
