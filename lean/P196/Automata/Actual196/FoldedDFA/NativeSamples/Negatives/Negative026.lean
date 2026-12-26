import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Negative026
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved negative index 575. -/
def row00 : NegativeWitness := ⟨⟨[2, 7], some 2⟩, []⟩

theorem row00_checked :
    checkBadChain row00.initial row00.tail = true := by
  decide +kernel

/-- Saved negative index 576. -/
def row01 : NegativeWitness := ⟨⟨[2, 7], some 4⟩, []⟩

theorem row01_checked :
    checkBadChain row01.initial row01.tail = true := by
  decide +kernel

/-- Saved negative index 577. -/
def row02 : NegativeWitness := ⟨⟨[2, 7], some 8⟩, []⟩

theorem row02_checked :
    checkBadChain row02.initial row02.tail = true := by
  decide +kernel

/-- Saved negative index 578. -/
def row03 : NegativeWitness := ⟨⟨[2, 7], some 16⟩, [⟨[4, 15], some 12⟩, ⟨[9, 11], some 6⟩, ⟨[10, 1, 8], none⟩, ⟨[1, 2, 9], some 16⟩, ⟨[2, 5, 9], some 12⟩, ⟨[4, 11, 9], some 4⟩, ⟨[9, 2, 9], some 10⟩, ⟨[18, 5, 9], some 0⟩, ⟨[9, 14, 14, 9], none⟩, ⟨[10, 4, 10, 5], some 0⟩, ⟨[1, 5, 5, 6, 5], none⟩]⟩

theorem row03_checked :
    checkBadChain row03.initial row03.tail = true := by
  decide +kernel

/-- Saved negative index 579. -/
def row04 : NegativeWitness := ⟨⟨[2, 7], some 18⟩, [⟨[4, 15], some 16⟩, ⟨[9, 11], some 14⟩, ⟨[10, 1, 7], none⟩, ⟨[1, 2, 8], some 14⟩, ⟨[2, 4, 17], some 8⟩, ⟨[4, 9, 14], some 18⟩, ⟨[9, 9, 9], some 18⟩, ⟨[10, 9, 9, 8], none⟩, ⟨[1, 0, 9, 18], some 16⟩, ⟨[2, 1, 9, 17], some 14⟩, ⟨[4, 3, 9, 15], some 10⟩, ⟨[8, 7, 9, 11], some 2⟩, ⟨[16, 15, 9, 2], some 6⟩, ⟨[7, 13, 5, 12, 8], none⟩, ⟨[15, 6, 12, 4, 17], none⟩, ⟨[6, 12, 9, 7, 12], some 16⟩, ⟨[13, 4, 9, 16, 5], some 14⟩, ⟨[4, 8, 14, 6, 12, 10], none⟩, ⟨[8, 17, 8, 14, 5, 2], none⟩, ⟨[17, 14, 18, 8, 11, 4], none⟩, ⟨[8, 13, 14, 17, 10, 6], some 8⟩, ⟨[17, 7, 10, 16, 1, 13], some 16⟩, ⟨[8, 15, 8, 8, 8, 5, 11], none⟩, ⟨[17, 10, 17, 16, 16, 11, 3], none⟩, ⟨[8, 9, 9, 15, 14, 9, 5], some 6⟩, ⟨[17, 9, 9, 11, 9, 9, 11], some 12⟩, ⟨[8, 8, 0, 2, 2, 0, 2, 5], none⟩]⟩

theorem row04_checked :
    checkBadChain row04.initial row04.tail = true := by
  decide +kernel

/-- Saved negative index 580. -/
def row05 : NegativeWitness := ⟨⟨[2, 7], none⟩, []⟩

theorem row05_checked :
    checkBadChain row05.initial row05.tail = true := by
  decide +kernel

/-- Saved negative index 581. -/
def row06 : NegativeWitness := ⟨⟨[2, 7, 2], none⟩, []⟩

theorem row06_checked :
    checkBadChain row06.initial row06.tail = true := by
  decide +kernel

/-- Saved negative index 582. -/
def row07 : NegativeWitness := ⟨⟨[2, 8], some 0⟩, []⟩

theorem row07_checked :
    checkBadChain row07.initial row07.tail = true := by
  decide +kernel

/-- Saved negative index 583. -/
def row08 : NegativeWitness := ⟨⟨[2, 8], some 8⟩, []⟩

theorem row08_checked :
    checkBadChain row08.initial row08.tail = true := by
  decide +kernel

/-- Saved negative index 584. -/
def row09 : NegativeWitness := ⟨⟨[2, 8], some 10⟩, [⟨[4, 17], some 0⟩, ⟨[9, 14], some 2⟩, ⟨[10, 4, 7], none⟩, ⟨[1, 5, 11], some 14⟩, ⟨[2, 11, 3], some 10⟩, ⟨[5, 2, 8], some 0⟩]⟩

theorem row09_checked :
    checkBadChain row09.initial row09.tail = true := by
  decide +kernel

/-- Saved negative index 585. -/
def row10 : NegativeWitness := ⟨⟨[2, 8], some 12⟩, [⟨[4, 17], some 4⟩, ⟨[9, 14], some 10⟩, ⟨[10, 4, 6], none⟩, ⟨[1, 5, 10], some 12⟩, ⟨[2, 11, 1], some 6⟩, ⟨[5, 2, 3], some 12⟩, ⟨[10, 4, 7], some 4⟩, ⟨[1, 5, 11, 11], none⟩, ⟨[2, 11, 3, 4], none⟩, ⟨[5, 2, 7, 8], none⟩]⟩

theorem row10_checked :
    checkBadChain row10.initial row10.tail = true := by
  decide +kernel

/-- Saved negative index 586. -/
def row11 : NegativeWitness := ⟨⟨[2, 8], some 14⟩, [⟨[4, 17], some 8⟩, ⟨[9, 14], some 18⟩, ⟨[10, 4, 14], none⟩, ⟨[1, 5, 9], some 10⟩, ⟨[2, 11, 9], some 0⟩, ⟨[5, 2, 9], some 2⟩]⟩

theorem row11_checked :
    checkBadChain row11.initial row11.tail = true := by
  decide +kernel

/-- Saved negative index 587. -/
def row12 : NegativeWitness := ⟨⟨[2, 8], some 16⟩, [⟨[4, 17], some 12⟩, ⟨[9, 15], some 6⟩, ⟨[10, 5, 12], none⟩, ⟨[1, 6, 8], some 6⟩]⟩

theorem row12_checked :
    checkBadChain row12.initial row12.tail = true := by
  decide +kernel

/-- Saved negative index 588. -/
def row13 : NegativeWitness := ⟨⟨[2, 8], some 18⟩, [⟨[4, 17], some 16⟩, ⟨[9, 15], some 14⟩, ⟨[10, 5, 11], none⟩, ⟨[1, 6, 7], some 4⟩]⟩

theorem row13_checked :
    checkBadChain row13.initial row13.tail = true := by
  decide +kernel

/-- Saved negative index 589. -/
def row14 : NegativeWitness := ⟨⟨[2, 8], none⟩, []⟩

theorem row14_checked :
    checkBadChain row14.initial row14.tail = true := by
  decide +kernel

/-- Saved negative index 590. -/
def row15 : NegativeWitness := ⟨⟨[2, 8, 0], none⟩, []⟩

theorem row15_checked :
    checkBadChain row15.initial row15.tail = true := by
  decide +kernel

/-- Saved negative index 591. -/
def row16 : NegativeWitness := ⟨⟨[2, 9], some 2⟩, []⟩

theorem row16_checked :
    checkBadChain row16.initial row16.tail = true := by
  decide +kernel

/-- Saved negative index 592. -/
def row17 : NegativeWitness := ⟨⟨[2, 9], some 6⟩, []⟩

theorem row17_checked :
    checkBadChain row17.initial row17.tail = true := by
  decide +kernel

/-- Saved negative index 593. -/
def row18 : NegativeWitness := ⟨⟨[2, 9], some 8⟩, []⟩

theorem row18_checked :
    checkBadChain row18.initial row18.tail = true := by
  decide +kernel

/-- Saved negative index 594. -/
def row19 : NegativeWitness := ⟨⟨[2, 9], some 14⟩, [⟨[5, 9], some 8⟩]⟩

theorem row19_checked :
    checkBadChain row19.initial row19.tail = true := by
  decide +kernel

/-- Saved negative index 595. -/
def row20 : NegativeWitness := ⟨⟨[2, 9], some 18⟩, [⟨[5, 9], some 16⟩, ⟨[11, 9], some 12⟩, ⟨[2, 2, 3], none⟩]⟩

theorem row20_checked :
    checkBadChain row20.initial row20.tail = true := by
  decide +kernel

/-- Saved negative index 596. -/
def row21 : NegativeWitness := ⟨⟨[2, 9], none⟩, []⟩

theorem row21_checked :
    checkBadChain row21.initial row21.tail = true := by
  decide +kernel

/-- Saved negative index 597. -/
def row22 : NegativeWitness := ⟨⟨[2, 9, 2], none⟩, []⟩

theorem row22_checked :
    checkBadChain row22.initial row22.tail = true := by
  decide +kernel

/-- Saved negative index 598. -/
def row23 : NegativeWitness := ⟨⟨[2], some 0⟩, []⟩

theorem row23_checked :
    checkBadChain row23.initial row23.tail = true := by
  decide +kernel

def rows : List NegativeWitness := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23]

def savedWords : List Word := [⟨[2, 7], some 2⟩, ⟨[2, 7], some 4⟩, ⟨[2, 7], some 8⟩, ⟨[2, 7], some 16⟩, ⟨[2, 7], some 18⟩, ⟨[2, 7], none⟩, ⟨[2, 7, 2], none⟩, ⟨[2, 8], some 0⟩, ⟨[2, 8], some 8⟩, ⟨[2, 8], some 10⟩, ⟨[2, 8], some 12⟩, ⟨[2, 8], some 14⟩, ⟨[2, 8], some 16⟩, ⟨[2, 8], some 18⟩, ⟨[2, 8], none⟩, ⟨[2, 8, 0], none⟩, ⟨[2, 9], some 2⟩, ⟨[2, 9], some 6⟩, ⟨[2, 9], some 8⟩, ⟨[2, 9], some 14⟩, ⟨[2, 9], some 18⟩, ⟨[2, 9], none⟩, ⟨[2, 9, 2], none⟩, ⟨[2], some 0⟩]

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
end Agent104.DFASafety.NativeSamples.Negative026
