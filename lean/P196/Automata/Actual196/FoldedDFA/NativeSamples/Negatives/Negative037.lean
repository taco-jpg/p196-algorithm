import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core
import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.Checks

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Negative037
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved negative index 822. -/
def row00 : NegativeWitness := ⟨⟨[4, 13], some 18⟩, [⟨[9, 7], some 18⟩, ⟨[18, 15], some 16⟩, ⟨[9, 15, 13], none⟩, ⟨[10, 5, 10], some 8⟩, ⟨[1, 6, 6, 9], none⟩]⟩

theorem row00_checked :
    checkBadChain row00.initial row00.tail = true := by
  decide +kernel

/-- Saved negative index 823. -/
def row01 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨149, by decide⟩

theorem row01_checked :
    checkBadChain row01.initial row01.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨149, by decide⟩

/-- Saved negative index 824. -/
def row02 : NegativeWitness := ⟨⟨[4, 14], some 10⟩, [⟨[9, 9], some 2⟩]⟩

theorem row02_checked :
    checkBadChain row02.initial row02.tail = true := by
  decide +kernel

/-- Saved negative index 825. -/
def row03 : NegativeWitness := ⟨⟨[4, 14], some 14⟩, [⟨[9, 9], some 10⟩, ⟨[10, 9, 0], none⟩, ⟨[1, 0, 10], some 0⟩, ⟨[2, 1, 0], some 2⟩]⟩

theorem row03_checked :
    checkBadChain row03.initial row03.tail = true := by
  decide +kernel

/-- Saved negative index 826. -/
def row04 : NegativeWitness := ⟨⟨[4, 14], some 16⟩, [⟨[9, 9], some 14⟩, ⟨[10, 9, 4], none⟩, ⟨[1, 0, 14], some 8⟩, ⟨[2, 1, 8], some 18⟩, ⟨[4, 2, 17], some 16⟩, ⟨[8, 5, 15], some 14⟩, ⟨[16, 11, 11], some 10⟩, ⟨[7, 9, 4, 3], none⟩]⟩

theorem row04_checked :
    checkBadChain row04.initial row04.tail = true := by
  decide +kernel

/-- Saved negative index 827. -/
def row05 : NegativeWitness := ⟨⟨[4, 14], some 18⟩, [⟨[9, 9], some 18⟩, ⟨[10, 9, 8], none⟩, ⟨[1, 0, 18], some 16⟩, ⟨[2, 1, 17], some 14⟩, ⟨[4, 3, 15], some 10⟩, ⟨[8, 7, 11], some 2⟩, ⟨[16, 15, 2], some 6⟩, ⟨[7, 13, 8, 8], none⟩, ⟨[15, 6, 17, 16], none⟩, ⟨[6, 12, 14, 15], some 14⟩, ⟨[13, 5, 10, 12], some 10⟩, ⟨[4, 9, 6, 4, 4], none⟩]⟩

theorem row05_checked :
    checkBadChain row05.initial row05.tail = true := by
  decide +kernel

/-- Saved negative index 828. -/
def row06 : NegativeWitness := ⟨⟨[4, 14], none⟩, [⟨[9, 9], none⟩]⟩

theorem row06_checked :
    checkBadChain row06.initial row06.tail = true := by
  decide +kernel

/-- Saved negative index 829. -/
def row07 : NegativeWitness := ⟨⟨[4, 15], some 2⟩, [⟨[9, 10], some 6⟩, ⟨[10, 0, 7], none⟩, ⟨[1, 1, 7], some 14⟩, ⟨[2, 2, 15], some 8⟩, ⟨[4, 5, 10], some 18⟩, ⟨[8, 11, 1], some 18⟩, ⟨[17, 2, 4], some 16⟩, ⟨[8, 10, 6, 11], none⟩, ⟨[17, 0, 14, 3], none⟩, ⟨[8, 8, 5, 8], some 6⟩]⟩

theorem row07_checked :
    checkBadChain row07.initial row07.tail = true := by
  decide +kernel

/-- Saved negative index 830. -/
def row08 : NegativeWitness := ⟨⟨[4, 15], some 14⟩, [⟨[9, 11], some 10⟩, ⟨[10, 1, 3], none⟩, ⟨[1, 2, 4], some 6⟩]⟩

theorem row08_checked :
    checkBadChain row08.initial row08.tail = true := by
  decide +kernel

/-- Saved negative index 831. -/
def row09 : NegativeWitness := ⟨⟨[4, 15], some 16⟩, [⟨[9, 11], some 14⟩, ⟨[10, 1, 7], none⟩, ⟨[1, 2, 8], some 14⟩, ⟨[2, 4, 17], some 8⟩, ⟨[4, 9, 14], some 18⟩, ⟨[9, 9, 9], some 18⟩, ⟨[10, 9, 9, 8], none⟩, ⟨[1, 0, 9, 18], some 16⟩, ⟨[2, 1, 9, 17], some 14⟩, ⟨[4, 3, 9, 15], some 10⟩, ⟨[8, 7, 9, 11], some 2⟩, ⟨[16, 15, 9, 2], some 6⟩, ⟨[7, 13, 5, 12, 8], none⟩, ⟨[15, 6, 12, 4, 17], none⟩, ⟨[6, 12, 9, 7, 12], some 16⟩, ⟨[13, 4, 9, 16, 5], some 14⟩, ⟨[4, 8, 14, 6, 12, 10], none⟩, ⟨[8, 17, 8, 14, 5, 2], none⟩, ⟨[17, 14, 18, 8, 11, 4], none⟩, ⟨[8, 13, 14, 17, 10, 6], some 8⟩, ⟨[17, 7, 10, 16, 1, 13], some 16⟩, ⟨[8, 15, 8, 8, 8, 5, 11], none⟩, ⟨[17, 10, 17, 16, 16, 11, 3], none⟩, ⟨[8, 9, 9, 15, 14, 9, 5], some 6⟩, ⟨[17, 9, 9, 11, 9, 9, 11], some 12⟩, ⟨[8, 8, 0, 2, 2, 0, 2, 5], none⟩]⟩

theorem row09_checked :
    checkBadChain row09.initial row09.tail = true := by
  decide +kernel

/-- Saved negative index 832. -/
def row10 : NegativeWitness := ⟨⟨[4, 15], some 18⟩, [⟨[9, 11], some 18⟩, ⟨[10, 1, 11], none⟩, ⟨[1, 2, 3], some 4⟩]⟩

theorem row10_checked :
    checkBadChain row10.initial row10.tail = true := by
  decide +kernel

/-- Saved negative index 833. -/
def row11 : NegativeWitness := ⟨⟨[4, 15], none⟩, [⟨[9, 11], none⟩, ⟨[10, 1], some 4⟩, ⟨[1, 2, 5], none⟩]⟩

theorem row11_checked :
    checkBadChain row11.initial row11.tail = true := by
  decide +kernel

def rows : List NegativeWitness := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11]

def savedWords : List Word := [⟨[4, 13], some 18⟩, ⟨[4, 13], none⟩, ⟨[4, 14], some 10⟩, ⟨[4, 14], some 14⟩, ⟨[4, 14], some 16⟩, ⟨[4, 14], some 18⟩, ⟨[4, 14], none⟩, ⟨[4, 15], some 2⟩, ⟨[4, 15], some 14⟩, ⟨[4, 15], some 16⟩, ⟨[4, 15], some 18⟩, ⟨[4, 15], none⟩]

theorem rows_checked :
    ∀ r ∈ rows, checkBadChain r.initial r.tail = true := by
  intro r hr
  change r ∈ [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11] at hr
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
end Agent104.DFASafety.NativeSamples.Negative037
