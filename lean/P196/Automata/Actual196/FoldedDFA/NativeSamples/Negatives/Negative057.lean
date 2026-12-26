import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Negative057
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved negative index 1260. -/
def row00 : NegativeWitness := ⟨⟨[7, 16], some 14⟩, [⟨[15, 13], some 10⟩, ⟨[6, 10, 5], none⟩, ⟨[13, 0, 11], none⟩, ⟨[4, 4, 2], some 4⟩]⟩

theorem row00_checked :
    checkBadChain row00.initial row00.tail = true := by
  decide +kernel

/-- Saved negative index 1261. -/
def row01 : NegativeWitness := ⟨⟨[7, 16], some 18⟩, [⟨[15, 13], some 18⟩, ⟨[6, 10, 13], none⟩, ⟨[13, 1, 8], none⟩, ⟨[4, 5, 9], some 16⟩, ⟨[8, 11, 9], some 12⟩, ⟨[17, 3, 0], some 6⟩, ⟨[8, 11, 3, 6], none⟩, ⟨[17, 2, 7, 12], none⟩, ⟨[8, 10, 9, 10], some 6⟩, ⟨[17, 1, 0, 1], some 14⟩, ⟨[8, 9, 1, 1, 6], none⟩]⟩

theorem row01_checked :
    checkBadChain row01.initial row01.tail = true := by
  decide +kernel

/-- Saved negative index 1262. -/
def row02 : NegativeWitness := ⟨⟨[7, 17], some 2⟩, [⟨[15, 14], some 6⟩, ⟨[6, 11, 11], none⟩, ⟨[13, 3, 4], none⟩, ⟨[4, 7, 7], some 8⟩]⟩

theorem row02_checked :
    checkBadChain row02.initial row02.tail = true := by
  decide +kernel

/-- Saved negative index 1263. -/
def row03 : NegativeWitness := ⟨⟨[7, 17], some 4⟩, [⟨[15, 14], some 10⟩, ⟨[6, 11, 6], none⟩, ⟨[13, 2, 13], none⟩, ⟨[4, 6, 6], some 8⟩]⟩

theorem row03_checked :
    checkBadChain row03.initial row03.tail = true := by
  decide +kernel

/-- Saved negative index 1264. -/
def row04 : NegativeWitness := ⟨⟨[7, 17], some 6⟩, [⟨[15, 14], some 14⟩, ⟨[6, 11, 10], none⟩, ⟨[13, 3, 2], none⟩, ⟨[4, 7, 5], some 4⟩]⟩

theorem row04_checked :
    checkBadChain row04.initial row04.tail = true := by
  decide +kernel

/-- Saved negative index 1265. -/
def row05 : NegativeWitness := ⟨⟨[7, 17], some 8⟩, [⟨[15, 14], some 18⟩, ⟨[6, 11, 14], none⟩, ⟨[13, 3, 10], none⟩, ⟨[4, 7, 4], some 2⟩]⟩

theorem row05_checked :
    checkBadChain row05.initial row05.tail = true := by
  decide +kernel

/-- Saved negative index 1266. -/
def row06 : NegativeWitness := ⟨⟨[7, 17], some 16⟩, [⟨[15, 15], some 14⟩, ⟨[6, 12, 11], none⟩, ⟨[13, 5, 4], none⟩, ⟨[4, 9, 9], some 8⟩]⟩

theorem row06_checked :
    checkBadChain row06.initial row06.tail = true := by
  decide +kernel

/-- Saved negative index 1267. -/
def row07 : NegativeWitness := ⟨⟨[7, 17], none⟩, [⟨[15, 15], none⟩, ⟨[6, 12], some 12⟩, ⟨[13, 5], some 6⟩, ⟨[4, 9, 11], none⟩, ⟨[9, 9, 3], none⟩]⟩

theorem row07_checked :
    checkBadChain row07.initial row07.tail = true := by
  decide +kernel

/-- Saved negative index 1268. -/
def row08 : NegativeWitness := ⟨⟨[7, 18], some 0⟩, [⟨[15, 16], some 2⟩, ⟨[6, 13, 9], none⟩, ⟨[13, 7, 0], none⟩, ⟨[4, 11, 7], some 0⟩, ⟨[9, 2, 15], some 0⟩, ⟨[18, 5, 10], some 2⟩, ⟨[9, 14, 6, 3], none⟩, ⟨[10, 4, 11, 9], some 6⟩, ⟨[1, 5, 6, 1, 16], none⟩, ⟨[2, 10, 12, 3, 13], none⟩, ⟨[5, 1, 5, 8, 7], none⟩]⟩

theorem row08_checked :
    checkBadChain row08.initial row08.tail = true := by
  decide +kernel

/-- Saved negative index 1269. -/
def row09 : NegativeWitness := ⟨⟨[7, 18], some 2⟩, [⟨[15, 16], some 6⟩, ⟨[6, 13, 13], none⟩, ⟨[13, 7, 8], none⟩, ⟨[4, 11, 15], some 16⟩, ⟨[9, 3, 12], some 14⟩, ⟨[18, 7, 5], some 10⟩, ⟨[9, 16, 12, 6], none⟩, ⟨[10, 6, 10, 9], some 12⟩, ⟨[1, 7, 7, 1, 3], none⟩]⟩

theorem row09_checked :
    checkBadChain row09.initial row09.tail = true := by
  decide +kernel

/-- Saved negative index 1270. -/
def row10 : NegativeWitness := ⟨⟨[7, 18], some 6⟩, [⟨[15, 16], some 14⟩, ⟨[6, 13, 12], none⟩, ⟨[13, 7, 6], none⟩, ⟨[4, 11, 13], some 12⟩, ⟨[9, 3, 8], some 6⟩]⟩

theorem row10_checked :
    checkBadChain row10.initial row10.tail = true := by
  decide +kernel

/-- Saved negative index 1271. -/
def row11 : NegativeWitness := ⟨⟨[7, 18], some 8⟩, [⟨[15, 16], some 18⟩, ⟨[6, 13, 16], none⟩, ⟨[13, 7, 14], none⟩, ⟨[4, 11, 12], some 10⟩, ⟨[9, 3, 6], some 2⟩]⟩

theorem row11_checked :
    checkBadChain row11.initial row11.tail = true := by
  decide +kernel

/-- Saved negative index 1272. -/
def row12 : NegativeWitness := ⟨⟨[7, 18], none⟩, [⟨[15, 17], none⟩, ⟨[6, 14], some 16⟩, ⟨[13, 9], some 14⟩, ⟨[4, 4, 5], none⟩]⟩

theorem row12_checked :
    checkBadChain row12.initial row12.tail = true := by
  decide +kernel

/-- Saved negative index 1273. -/
def row13 : NegativeWitness := ⟨⟨[7, 2], some 0⟩, []⟩

theorem row13_checked :
    checkBadChain row13.initial row13.tail = true := by
  decide +kernel

/-- Saved negative index 1274. -/
def row14 : NegativeWitness := ⟨⟨[7, 2], some 2⟩, []⟩

theorem row14_checked :
    checkBadChain row14.initial row14.tail = true := by
  decide +kernel

/-- Saved negative index 1275. -/
def row15 : NegativeWitness := ⟨⟨[7, 2], some 4⟩, []⟩

theorem row15_checked :
    checkBadChain row15.initial row15.tail = true := by
  decide +kernel

/-- Saved negative index 1276. -/
def row16 : NegativeWitness := ⟨⟨[7, 2], some 10⟩, [⟨[14, 5], some 0⟩, ⟨[5, 10, 5], none⟩, ⟨[11, 0, 11], none⟩]⟩

theorem row16_checked :
    checkBadChain row16.initial row16.tail = true := by
  decide +kernel

def rows : List NegativeWitness := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16]

def savedWords : List Word := [⟨[7, 16], some 14⟩, ⟨[7, 16], some 18⟩, ⟨[7, 17], some 2⟩, ⟨[7, 17], some 4⟩, ⟨[7, 17], some 6⟩, ⟨[7, 17], some 8⟩, ⟨[7, 17], some 16⟩, ⟨[7, 17], none⟩, ⟨[7, 18], some 0⟩, ⟨[7, 18], some 2⟩, ⟨[7, 18], some 6⟩, ⟨[7, 18], some 8⟩, ⟨[7, 18], none⟩, ⟨[7, 2], some 0⟩, ⟨[7, 2], some 2⟩, ⟨[7, 2], some 4⟩, ⟨[7, 2], some 10⟩]

theorem rows_checked :
    ∀ r ∈ rows, checkBadChain r.initial r.tail = true := by
  intro r hr
  change r ∈ [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16] at hr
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
end Agent104.DFASafety.NativeSamples.Negative057
