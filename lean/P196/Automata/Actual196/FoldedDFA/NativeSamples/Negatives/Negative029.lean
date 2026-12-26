import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Negative029
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved negative index 646. -/
def row00 : NegativeWitness := ⟨⟨[3, 12], some 8⟩, [⟨[7, 4], some 18⟩, ⟨[14, 9], some 16⟩, ⟨[5, 5, 7], none⟩]⟩

theorem row00_checked :
    checkBadChain row00.initial row00.tail = true := by
  decide +kernel

/-- Saved negative index 647. -/
def row01 : NegativeWitness := ⟨⟨[3, 12], some 10⟩, [⟨[7, 5], some 2⟩]⟩

theorem row01_checked :
    checkBadChain row01.initial row01.tail = true := by
  decide +kernel

/-- Saved negative index 648. -/
def row02 : NegativeWitness := ⟨⟨[3, 12], some 14⟩, [⟨[7, 5], some 10⟩, ⟨[14, 11], some 0⟩, ⟨[5, 7, 2], none⟩]⟩

theorem row02_checked :
    checkBadChain row02.initial row02.tail = true := by
  decide +kernel

/-- Saved negative index 649. -/
def row03 : NegativeWitness := ⟨⟨[3, 12], some 16⟩, [⟨[7, 5], some 14⟩, ⟨[14, 11], some 8⟩, ⟨[5, 7, 10], none⟩, ⟨[10, 15, 1], none⟩, ⟨[1, 7, 7], some 2⟩]⟩

theorem row03_checked :
    checkBadChain row03.initial row03.tail = true := by
  decide +kernel

/-- Saved negative index 650. -/
def row04 : NegativeWitness := ⟨⟨[3, 12], some 18⟩, [⟨[7, 5], some 18⟩, ⟨[14, 11], some 16⟩, ⟨[5, 7, 9], none⟩]⟩

theorem row04_checked :
    checkBadChain row04.initial row04.tail = true := by
  decide +kernel

/-- Saved negative index 651. -/
def row05 : NegativeWitness := ⟨⟨[3, 13], some 0⟩, [⟨[7, 6], some 2⟩]⟩

theorem row05_checked :
    checkBadChain row05.initial row05.tail = true := by
  decide +kernel

/-- Saved negative index 652. -/
def row06 : NegativeWitness := ⟨⟨[3, 13], some 2⟩, [⟨[7, 6], some 6⟩]⟩

theorem row06_checked :
    checkBadChain row06.initial row06.tail = true := by
  decide +kernel

/-- Saved negative index 653. -/
def row07 : NegativeWitness := ⟨⟨[3, 13], some 4⟩, [⟨[7, 6], some 10⟩, ⟨[14, 13], some 0⟩, ⟨[5, 9, 4], none⟩]⟩

theorem row07_checked :
    checkBadChain row07.initial row07.tail = true := by
  decide +kernel

/-- Saved negative index 654. -/
def row08 : NegativeWitness := ⟨⟨[3, 13], some 10⟩, [⟨[7, 7], some 2⟩]⟩

theorem row08_checked :
    checkBadChain row08.initial row08.tail = true := by
  decide +kernel

/-- Saved negative index 655. -/
def row09 : NegativeWitness := ⟨⟨[3, 13], none⟩, [⟨[7, 7], none⟩]⟩

theorem row09_checked :
    checkBadChain row09.initial row09.tail = true := by
  decide +kernel

/-- Saved negative index 656. -/
def row10 : NegativeWitness := ⟨⟨[3, 14], some 0⟩, [⟨[7, 8], some 2⟩]⟩

theorem row10_checked :
    checkBadChain row10.initial row10.tail = true := by
  decide +kernel

/-- Saved negative index 657. -/
def row11 : NegativeWitness := ⟨⟨[3, 14], some 6⟩, [⟨[7, 8], some 14⟩, ⟨[14, 17], some 8⟩, ⟨[5, 13, 16], none⟩, ⟨[11, 7, 14], none⟩, ⟨[2, 9, 12], some 10⟩, ⟨[5, 9, 5], some 2⟩]⟩

theorem row11_checked :
    checkBadChain row11.initial row11.tail = true := by
  decide +kernel

/-- Saved negative index 658. -/
def row12 : NegativeWitness := ⟨⟨[3, 14], some 10⟩, [⟨[7, 9], some 2⟩]⟩

theorem row12_checked :
    checkBadChain row12.initial row12.tail = true := by
  decide +kernel

/-- Saved negative index 659. -/
def row13 : NegativeWitness := ⟨⟨[3, 14], some 14⟩, [⟨[7, 9], some 10⟩, ⟨[15, 9], some 0⟩, ⟨[6, 5, 10], none⟩, ⟨[12, 11, 1], none⟩, ⟨[3, 5, 3], some 2⟩]⟩

theorem row13_checked :
    checkBadChain row13.initial row13.tail = true := by
  decide +kernel

/-- Saved negative index 660. -/
def row14 : NegativeWitness := ⟨⟨[3, 14], some 18⟩, [⟨[7, 9], some 18⟩, ⟨[15, 9], some 16⟩, ⟨[6, 6, 7], none⟩]⟩

theorem row14_checked :
    checkBadChain row14.initial row14.tail = true := by
  decide +kernel

/-- Saved negative index 661. -/
def row15 : NegativeWitness := ⟨⟨[3, 15], some 0⟩, [⟨[7, 10], some 2⟩, ⟨[15, 0], some 6⟩, ⟨[6, 6, 6], none⟩]⟩

theorem row15_checked :
    checkBadChain row15.initial row15.tail = true := by
  decide +kernel

/-- Saved negative index 662. -/
def row16 : NegativeWitness := ⟨⟨[3, 15], some 8⟩, [⟨[7, 10], some 18⟩, ⟨[15, 1], some 18⟩, ⟨[6, 7, 10], none⟩, ⟨[12, 15, 1], none⟩, ⟨[3, 9, 7], some 2⟩]⟩

theorem row16_checked :
    checkBadChain row16.initial row16.tail = true := by
  decide +kernel

/-- Saved negative index 663. -/
def row17 : NegativeWitness := ⟨⟨[3, 15], some 18⟩, [⟨[7, 11], some 18⟩, ⟨[15, 3], some 18⟩, ⟨[6, 9, 12], none⟩, ⟨[13, 9, 5], none⟩, ⟨[4, 3, 15], some 10⟩, ⟨[8, 7, 11], some 2⟩, ⟨[16, 15, 2], some 6⟩, ⟨[7, 13, 8, 8], none⟩, ⟨[15, 6, 17, 16], none⟩, ⟨[6, 12, 14, 15], some 14⟩, ⟨[13, 5, 10, 12], some 10⟩, ⟨[4, 9, 6, 4, 4], none⟩]⟩

theorem row17_checked :
    checkBadChain row17.initial row17.tail = true := by
  decide +kernel

/-- Saved negative index 664. -/
def row18 : NegativeWitness := ⟨⟨[3, 15], none⟩, [⟨[7, 11], none⟩, ⟨[15, 3], none⟩, ⟨[6, 9], some 6⟩]⟩

theorem row18_checked :
    checkBadChain row18.initial row18.tail = true := by
  decide +kernel

/-- Saved negative index 665. -/
def row19 : NegativeWitness := ⟨⟨[3, 16], some 2⟩, [⟨[7, 12], some 6⟩, ⟨[15, 4], some 14⟩, ⟨[6, 10, 9], none⟩, ⟨[13, 1, 0], none⟩, ⟨[4, 5, 1], some 0⟩]⟩

theorem row19_checked :
    checkBadChain row19.initial row19.tail = true := by
  decide +kernel

/-- Saved negative index 666. -/
def row20 : NegativeWitness := ⟨⟨[3, 16], some 6⟩, [⟨[7, 12], some 14⟩, ⟨[15, 5], some 10⟩, ⟨[6, 11, 6], none⟩, ⟨[13, 2, 13], none⟩, ⟨[4, 6, 6], some 8⟩]⟩

theorem row20_checked :
    checkBadChain row20.initial row20.tail = true := by
  decide +kernel

def rows : List NegativeWitness := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20]

def savedWords : List Word := [⟨[3, 12], some 8⟩, ⟨[3, 12], some 10⟩, ⟨[3, 12], some 14⟩, ⟨[3, 12], some 16⟩, ⟨[3, 12], some 18⟩, ⟨[3, 13], some 0⟩, ⟨[3, 13], some 2⟩, ⟨[3, 13], some 4⟩, ⟨[3, 13], some 10⟩, ⟨[3, 13], none⟩, ⟨[3, 14], some 0⟩, ⟨[3, 14], some 6⟩, ⟨[3, 14], some 10⟩, ⟨[3, 14], some 14⟩, ⟨[3, 14], some 18⟩, ⟨[3, 15], some 0⟩, ⟨[3, 15], some 8⟩, ⟨[3, 15], some 18⟩, ⟨[3, 15], none⟩, ⟨[3, 16], some 2⟩, ⟨[3, 16], some 6⟩]

theorem rows_checked :
    ∀ r ∈ rows, checkBadChain r.initial r.tail = true := by
  intro r hr
  change r ∈ [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20] at hr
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
end Agent104.DFASafety.NativeSamples.Negative029
