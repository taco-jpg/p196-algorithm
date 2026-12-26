import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core
import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.Checks

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Negative016
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved negative index 358. -/
def row00 : NegativeWitness := ⟨⟨[13], some 0⟩, [⟨[4, 4], none⟩]⟩

theorem row00_checked :
    checkBadChain row00.initial row00.tail = true := by
  decide +kernel

/-- Saved negative index 359. -/
def row01 : NegativeWitness := ⟨⟨[13], some 2⟩, [⟨[4, 6], none⟩]⟩

theorem row01_checked :
    checkBadChain row01.initial row01.tail = true := by
  decide +kernel

/-- Saved negative index 360. -/
def row02 : NegativeWitness := ⟨⟨[13], some 4⟩, [⟨[4, 8], none⟩]⟩

theorem row02_checked :
    checkBadChain row02.initial row02.tail = true := by
  decide +kernel

/-- Saved negative index 361. -/
def row03 : NegativeWitness := ⟨⟨[13], some 6⟩, [⟨[4, 10], none⟩, ⟨[9, 1], none⟩]⟩

theorem row03_checked :
    checkBadChain row03.initial row03.tail = true := by
  decide +kernel

/-- Saved negative index 362. -/
def row04 : NegativeWitness := ⟨⟨[13], some 8⟩, [⟨[4, 12], none⟩, ⟨[9, 5], none⟩]⟩

theorem row04_checked :
    checkBadChain row04.initial row04.tail = true := by
  decide +kernel

/-- Saved negative index 363. -/
def row05 : NegativeWitness := ⟨⟨[13], some 10⟩, [⟨[4, 5], none⟩]⟩

theorem row05_checked :
    checkBadChain row05.initial row05.tail = true := by
  decide +kernel

/-- Saved negative index 364. -/
def row06 : NegativeWitness := ⟨⟨[13], some 12⟩, [⟨[4, 7], none⟩]⟩

theorem row06_checked :
    checkBadChain row06.initial row06.tail = true := by
  decide +kernel

/-- Saved negative index 365. -/
def row07 : NegativeWitness := ⟨⟨[13], some 14⟩, [⟨[4, 9], none⟩]⟩

theorem row07_checked :
    checkBadChain row07.initial row07.tail = true := by
  decide +kernel

/-- Saved negative index 366. -/
def row08 : NegativeWitness := ⟨⟨[13], some 16⟩, [⟨[4, 11], none⟩, ⟨[9, 3], none⟩]⟩

theorem row08_checked :
    checkBadChain row08.initial row08.tail = true := by
  decide +kernel

/-- Saved negative index 367. -/
def row09 : NegativeWitness := ⟨⟨[13], some 18⟩, [⟨[4, 13], none⟩, ⟨[9, 7], none⟩]⟩

theorem row09_checked :
    checkBadChain row09.initial row09.tail = true := by
  decide +kernel

/-- Saved negative index 368. -/
def row10 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨113, by decide⟩

theorem row10_checked :
    checkBadChain row10.initial row10.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨113, by decide⟩

/-- Saved negative index 369. -/
def row11 : NegativeWitness := ⟨⟨[14], some 0⟩, [⟨[5, 5], none⟩]⟩

theorem row11_checked :
    checkBadChain row11.initial row11.tail = true := by
  decide +kernel

/-- Saved negative index 370. -/
def row12 : NegativeWitness := ⟨⟨[14], some 2⟩, [⟨[5, 7], none⟩]⟩

theorem row12_checked :
    checkBadChain row12.initial row12.tail = true := by
  decide +kernel

/-- Saved negative index 371. -/
def row13 : NegativeWitness := ⟨⟨[14], some 4⟩, [⟨[5, 9], none⟩]⟩

theorem row13_checked :
    checkBadChain row13.initial row13.tail = true := by
  decide +kernel

/-- Saved negative index 372. -/
def row14 : NegativeWitness := ⟨⟨[14], some 6⟩, [⟨[5, 11], none⟩, ⟨[11, 3], none⟩, ⟨[2, 5], some 6⟩]⟩

theorem row14_checked :
    checkBadChain row14.initial row14.tail = true := by
  decide +kernel

/-- Saved negative index 373. -/
def row15 : NegativeWitness := ⟨⟨[14], some 8⟩, [⟨[5, 13], none⟩, ⟨[11, 7], none⟩, ⟨[2, 9], some 14⟩, ⟨[5, 9], some 8⟩]⟩

theorem row15_checked :
    checkBadChain row15.initial row15.tail = true := by
  decide +kernel

/-- Saved negative index 374. -/
def row16 : NegativeWitness := ⟨⟨[14], some 10⟩, [⟨[5, 6], none⟩]⟩

theorem row16_checked :
    checkBadChain row16.initial row16.tail = true := by
  decide +kernel

/-- Saved negative index 375. -/
def row17 : NegativeWitness := ⟨⟨[14], some 12⟩, [⟨[5, 8], none⟩]⟩

theorem row17_checked :
    checkBadChain row17.initial row17.tail = true := by
  decide +kernel

/-- Saved negative index 376. -/
def row18 : NegativeWitness := ⟨⟨[14], some 14⟩, [⟨[5, 10], none⟩, ⟨[11, 1], none⟩, ⟨[2, 3], some 2⟩]⟩

theorem row18_checked :
    checkBadChain row18.initial row18.tail = true := by
  decide +kernel

/-- Saved negative index 377. -/
def row19 : NegativeWitness := ⟨⟨[14], some 16⟩, [⟨[5, 12], none⟩, ⟨[11, 5], none⟩, ⟨[2, 7], some 10⟩, ⟨[4, 15], some 0⟩, ⟨[9, 10], some 2⟩, ⟨[10, 0, 3], none⟩, ⟨[1, 1, 3], some 6⟩]⟩

theorem row19_checked :
    checkBadChain row19.initial row19.tail = true := by
  decide +kernel

/-- Saved negative index 378. -/
def row20 : NegativeWitness := ⟨⟨[14], some 18⟩, [⟨[5, 14], none⟩, ⟨[11, 9], none⟩, ⟨[2, 2], some 0⟩]⟩

theorem row20_checked :
    checkBadChain row20.initial row20.tail = true := by
  decide +kernel

/-- Saved negative index 379. -/
def row21 : NegativeWitness := ⟨⟨[14], none⟩, [⟨[5], some 10⟩, ⟨[11], some 0⟩]⟩

theorem row21_checked :
    checkBadChain row21.initial row21.tail = true := by
  decide +kernel

/-- Saved negative index 380. -/
def row22 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨47, by decide⟩

theorem row22_checked :
    checkBadChain row22.initial row22.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨47, by decide⟩

/-- Saved negative index 381. -/
def row23 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨151, by decide⟩

theorem row23_checked :
    checkBadChain row23.initial row23.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨151, by decide⟩

def rows : List NegativeWitness := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23]

def savedWords : List Word := [⟨[13], some 0⟩, ⟨[13], some 2⟩, ⟨[13], some 4⟩, ⟨[13], some 6⟩, ⟨[13], some 8⟩, ⟨[13], some 10⟩, ⟨[13], some 12⟩, ⟨[13], some 14⟩, ⟨[13], some 16⟩, ⟨[13], some 18⟩, ⟨[13], none⟩, ⟨[14], some 0⟩, ⟨[14], some 2⟩, ⟨[14], some 4⟩, ⟨[14], some 6⟩, ⟨[14], some 8⟩, ⟨[14], some 10⟩, ⟨[14], some 12⟩, ⟨[14], some 14⟩, ⟨[14], some 16⟩, ⟨[14], some 18⟩, ⟨[14], none⟩, ⟨[15, 10], none⟩, ⟨[15, 11], some 14⟩]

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
end Agent104.DFASafety.NativeSamples.Negative016
