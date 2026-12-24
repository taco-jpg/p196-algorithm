import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core
import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.Checks

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Negative014
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved negative index 310. -/
def row00 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨53, by decide⟩

theorem row00_checked :
    checkBadChain row00.initial row00.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨53, by decide⟩

/-- Saved negative index 311. -/
def row01 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨128, by decide⟩

theorem row01_checked :
    checkBadChain row01.initial row01.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨128, by decide⟩

/-- Saved negative index 312. -/
def row02 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨3, by decide⟩

theorem row02_checked :
    checkBadChain row02.initial row02.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨3, by decide⟩

/-- Saved negative index 313. -/
def row03 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨73, by decide⟩

theorem row03_checked :
    checkBadChain row03.initial row03.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨73, by decide⟩

/-- Saved negative index 314. -/
def row04 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨21, by decide⟩

theorem row04_checked :
    checkBadChain row04.initial row04.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨21, by decide⟩

/-- Saved negative index 315. -/
def row05 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨70, by decide⟩

theorem row05_checked :
    checkBadChain row05.initial row05.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨70, by decide⟩

/-- Saved negative index 316. -/
def row06 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨84, by decide⟩

theorem row06_checked :
    checkBadChain row06.initial row06.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨84, by decide⟩

/-- Saved negative index 317. -/
def row07 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨95, by decide⟩

theorem row07_checked :
    checkBadChain row07.initial row07.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨95, by decide⟩

/-- Saved negative index 318. -/
def row08 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨93, by decide⟩

theorem row08_checked :
    checkBadChain row08.initial row08.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨93, by decide⟩

/-- Saved negative index 319. -/
def row09 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨88, by decide⟩

theorem row09_checked :
    checkBadChain row09.initial row09.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨88, by decide⟩

/-- Saved negative index 320. -/
def row10 : NegativeWitness := ⟨⟨[10], some 2⟩, [⟨[1, 3], none⟩]⟩

theorem row10_checked :
    checkBadChain row10.initial row10.tail = true := by
  decide +kernel

/-- Saved negative index 321. -/
def row11 : NegativeWitness := ⟨⟨[10], some 4⟩, [⟨[1, 5], none⟩]⟩

theorem row11_checked :
    checkBadChain row11.initial row11.tail = true := by
  decide +kernel

/-- Saved negative index 322. -/
def row12 : NegativeWitness := ⟨⟨[10], some 6⟩, [⟨[1, 7], none⟩]⟩

theorem row12_checked :
    checkBadChain row12.initial row12.tail = true := by
  decide +kernel

/-- Saved negative index 323. -/
def row13 : NegativeWitness := ⟨⟨[10], some 8⟩, [⟨[1, 9], none⟩]⟩

theorem row13_checked :
    checkBadChain row13.initial row13.tail = true := by
  decide +kernel

/-- Saved negative index 324. -/
def row14 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨86, by decide⟩

theorem row14_checked :
    checkBadChain row14.initial row14.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨86, by decide⟩

/-- Saved negative index 325. -/
def row15 : NegativeWitness := ⟨⟨[10], some 12⟩, [⟨[1, 4], none⟩]⟩

theorem row15_checked :
    checkBadChain row15.initial row15.tail = true := by
  decide +kernel

/-- Saved negative index 326. -/
def row16 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨94, by decide⟩

theorem row16_checked :
    checkBadChain row16.initial row16.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨94, by decide⟩

/-- Saved negative index 327. -/
def row17 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨92, by decide⟩

theorem row17_checked :
    checkBadChain row17.initial row17.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨92, by decide⟩

/-- Saved negative index 328. -/
def row18 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨91, by decide⟩

theorem row18_checked :
    checkBadChain row18.initial row18.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨91, by decide⟩

/-- Saved negative index 329. -/
def row19 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨40, by decide⟩

theorem row19_checked :
    checkBadChain row19.initial row19.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨40, by decide⟩

/-- Saved negative index 330. -/
def row20 : NegativeWitness := ⟨⟨[11, 0], none⟩, []⟩

theorem row20_checked :
    checkBadChain row20.initial row20.tail = true := by
  decide +kernel

/-- Saved negative index 331. -/
def row21 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨56, by decide⟩

theorem row21_checked :
    checkBadChain row21.initial row21.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨56, by decide⟩

/-- Saved negative index 332. -/
def row22 : NegativeWitness := ⟨⟨[11, 11], some 0⟩, []⟩

theorem row22_checked :
    checkBadChain row22.initial row22.tail = true := by
  decide +kernel

/-- Saved negative index 333. -/
def row23 : NegativeWitness := ⟨⟨[11, 11], none⟩, []⟩

theorem row23_checked :
    checkBadChain row23.initial row23.tail = true := by
  decide +kernel

def rows : List NegativeWitness := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23]

def savedWords : List Word := [⟨[10, 6, 11, 10], none⟩, ⟨[10, 6, 14], some 10⟩, ⟨[10, 6, 2], none⟩, ⟨[10, 6, 3], some 10⟩, ⟨[10, 6, 3, 2], none⟩, ⟨[10, 6, 7], some 0⟩, ⟨[10, 7], some 0⟩, ⟨[10, 7], none⟩, ⟨[10, 7, 11, 10], none⟩, ⟨[10], some 0⟩, ⟨[10], some 2⟩, ⟨[10], some 4⟩, ⟨[10], some 6⟩, ⟨[10], some 8⟩, ⟨[10], some 10⟩, ⟨[10], some 12⟩, ⟨[10], some 14⟩, ⟨[10], some 16⟩, ⟨[10], some 18⟩, ⟨[10], none⟩, ⟨[11, 0], none⟩, ⟨[11, 10], none⟩, ⟨[11, 11], some 0⟩, ⟨[11, 11], none⟩]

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
end Agent104.DFASafety.NativeSamples.Negative014
