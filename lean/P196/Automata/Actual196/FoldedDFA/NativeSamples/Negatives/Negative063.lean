import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Negative063
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved negative index 1366. -/
def row00 : NegativeWitness := ⟨⟨[8, 3], some 2⟩, []⟩

theorem row00_checked :
    checkBadChain row00.initial row00.tail = true := by
  decide +kernel

/-- Saved negative index 1367. -/
def row01 : NegativeWitness := ⟨⟨[8, 3], some 6⟩, []⟩

theorem row01_checked :
    checkBadChain row01.initial row01.tail = true := by
  decide +kernel

/-- Saved negative index 1368. -/
def row02 : NegativeWitness := ⟨⟨[8, 3], some 8⟩, []⟩

theorem row02_checked :
    checkBadChain row02.initial row02.tail = true := by
  decide +kernel

/-- Saved negative index 1369. -/
def row03 : NegativeWitness := ⟨⟨[8, 3], some 10⟩, [⟨[16, 7], some 0⟩, ⟨[7, 14, 7], none⟩, ⟨[15, 8, 15], none⟩, ⟨[6, 14, 14], some 12⟩, ⟨[13, 9, 10], some 6⟩, ⟨[4, 4, 1, 7], none⟩]⟩

theorem row03_checked :
    checkBadChain row03.initial row03.tail = true := by
  decide +kernel

/-- Saved negative index 1370. -/
def row04 : NegativeWitness := ⟨⟨[8, 3], none⟩, []⟩

theorem row04_checked :
    checkBadChain row04.initial row04.tail = true := by
  decide +kernel

/-- Saved negative index 1371. -/
def row05 : NegativeWitness := ⟨⟨[8, 4], some 0⟩, []⟩

theorem row05_checked :
    checkBadChain row05.initial row05.tail = true := by
  decide +kernel

/-- Saved negative index 1372. -/
def row06 : NegativeWitness := ⟨⟨[8, 4], some 2⟩, []⟩

theorem row06_checked :
    checkBadChain row06.initial row06.tail = true := by
  decide +kernel

/-- Saved negative index 1373. -/
def row07 : NegativeWitness := ⟨⟨[8, 4], some 14⟩, [⟨[16, 9], some 8⟩, ⟨[7, 6, 18], none⟩, ⟨[14, 13, 17], none⟩, ⟨[5, 9, 12], some 16⟩, ⟨[11, 9, 5], some 14⟩, ⟨[2, 1, 15, 10], none⟩, ⟨[4, 3, 11, 2], none⟩, ⟨[8, 7, 2, 5], none⟩]⟩

theorem row07_checked :
    checkBadChain row07.initial row07.tail = true := by
  decide +kernel

/-- Saved negative index 1374. -/
def row08 : NegativeWitness := ⟨⟨[8, 4], none⟩, []⟩

theorem row08_checked :
    checkBadChain row08.initial row08.tail = true := by
  decide +kernel

/-- Saved negative index 1375. -/
def row09 : NegativeWitness := ⟨⟨[8, 5], some 0⟩, []⟩

theorem row09_checked :
    checkBadChain row09.initial row09.tail = true := by
  decide +kernel

/-- Saved negative index 1376. -/
def row10 : NegativeWitness := ⟨⟨[8, 5], some 4⟩, []⟩

theorem row10_checked :
    checkBadChain row10.initial row10.tail = true := by
  decide +kernel

/-- Saved negative index 1377. -/
def row11 : NegativeWitness := ⟨⟨[8, 5], some 6⟩, []⟩

theorem row11_checked :
    checkBadChain row11.initial row11.tail = true := by
  decide +kernel

/-- Saved negative index 1378. -/
def row12 : NegativeWitness := ⟨⟨[8, 5], some 8⟩, []⟩

theorem row12_checked :
    checkBadChain row12.initial row12.tail = true := by
  decide +kernel

/-- Saved negative index 1379. -/
def row13 : NegativeWitness := ⟨⟨[8, 5], none⟩, []⟩

theorem row13_checked :
    checkBadChain row13.initial row13.tail = true := by
  decide +kernel

/-- Saved negative index 1380. -/
def row14 : NegativeWitness := ⟨⟨[8, 6], some 2⟩, []⟩

theorem row14_checked :
    checkBadChain row14.initial row14.tail = true := by
  decide +kernel

/-- Saved negative index 1381. -/
def row15 : NegativeWitness := ⟨⟨[8, 7], some 0⟩, []⟩

theorem row15_checked :
    checkBadChain row15.initial row15.tail = true := by
  decide +kernel

/-- Saved negative index 1382. -/
def row16 : NegativeWitness := ⟨⟨[8, 7], some 4⟩, []⟩

theorem row16_checked :
    checkBadChain row16.initial row16.tail = true := by
  decide +kernel

/-- Saved negative index 1383. -/
def row17 : NegativeWitness := ⟨⟨[8, 7], none⟩, []⟩

theorem row17_checked :
    checkBadChain row17.initial row17.tail = true := by
  decide +kernel

/-- Saved negative index 1384. -/
def row18 : NegativeWitness := ⟨⟨[8, 8], some 0⟩, []⟩

theorem row18_checked :
    checkBadChain row18.initial row18.tail = true := by
  decide +kernel

/-- Saved negative index 1385. -/
def row19 : NegativeWitness := ⟨⟨[8, 8], some 6⟩, []⟩

theorem row19_checked :
    checkBadChain row19.initial row19.tail = true := by
  decide +kernel

/-- Saved negative index 1386. -/
def row20 : NegativeWitness := ⟨⟨[8, 8], some 10⟩, [⟨[16, 17], some 0⟩, ⟨[7, 15, 8], none⟩, ⟨[15, 10, 17], none⟩, ⟨[6, 7, 9], some 16⟩, ⟨[12, 15, 9], some 12⟩, ⟨[3, 9, 6, 3], none⟩]⟩

theorem row20_checked :
    checkBadChain row20.initial row20.tail = true := by
  decide +kernel

/-- Saved negative index 1387. -/
def row21 : NegativeWitness := ⟨⟨[8, 8], some 16⟩, [⟨[16, 17], some 12⟩, ⟨[7, 15, 11], none⟩, ⟨[15, 11, 4], none⟩, ⟨[6, 8, 6], some 8⟩]⟩

theorem row21_checked :
    checkBadChain row21.initial row21.tail = true := by
  decide +kernel

/-- Saved negative index 1388. -/
def row22 : NegativeWitness := ⟨⟨[8, 8], some 18⟩, [⟨[16, 17], some 16⟩, ⟨[7, 15, 15], none⟩, ⟨[15, 11, 12], none⟩, ⟨[6, 8, 5], some 6⟩]⟩

theorem row22_checked :
    checkBadChain row22.initial row22.tail = true := by
  decide +kernel

/-- Saved negative index 1389. -/
def row23 : NegativeWitness := ⟨⟨[8, 8], none⟩, []⟩

theorem row23_checked :
    checkBadChain row23.initial row23.tail = true := by
  decide +kernel

def rows : List NegativeWitness := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23]

def savedWords : List Word := [⟨[8, 3], some 2⟩, ⟨[8, 3], some 6⟩, ⟨[8, 3], some 8⟩, ⟨[8, 3], some 10⟩, ⟨[8, 3], none⟩, ⟨[8, 4], some 0⟩, ⟨[8, 4], some 2⟩, ⟨[8, 4], some 14⟩, ⟨[8, 4], none⟩, ⟨[8, 5], some 0⟩, ⟨[8, 5], some 4⟩, ⟨[8, 5], some 6⟩, ⟨[8, 5], some 8⟩, ⟨[8, 5], none⟩, ⟨[8, 6], some 2⟩, ⟨[8, 7], some 0⟩, ⟨[8, 7], some 4⟩, ⟨[8, 7], none⟩, ⟨[8, 8], some 0⟩, ⟨[8, 8], some 6⟩, ⟨[8, 8], some 10⟩, ⟨[8, 8], some 16⟩, ⟨[8, 8], some 18⟩, ⟨[8, 8], none⟩]

theorem rows_checked :
    ∀ r ∈ rows, checkBadChain r.initial r.tail = true := by
  intro r hr
  change r ∈ [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23] at hr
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
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row22_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row23_checked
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
end Agent104.DFASafety.NativeSamples.Negative063
