import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core
import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.Checks

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Negative013
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved negative index 286. -/
def row00 : NegativeWitness := ⟨⟨[1], some 8⟩, []⟩

theorem row00_checked :
    checkBadChain row00.initial row00.tail = true := by
  decide +kernel

/-- Saved negative index 287. -/
def row01 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨127, by decide⟩

theorem row01_checked :
    checkBadChain row01.initial row01.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨127, by decide⟩

/-- Saved negative index 288. -/
def row02 : NegativeWitness := ⟨⟨[1], some 12⟩, [⟨[3], some 4⟩]⟩

theorem row02_checked :
    checkBadChain row02.initial row02.tail = true := by
  decide +kernel

/-- Saved negative index 289. -/
def row03 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨174, by decide⟩

theorem row03_checked :
    checkBadChain row03.initial row03.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨174, by decide⟩

/-- Saved negative index 290. -/
def row04 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨169, by decide⟩

theorem row04_checked :
    checkBadChain row04.initial row04.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨169, by decide⟩

/-- Saved negative index 291. -/
def row05 : NegativeWitness := ⟨⟨[1], some 18⟩, [⟨[3], some 16⟩, ⟨[7], some 12⟩, ⟨[15], some 4⟩, ⟨[6, 10], none⟩, ⟨[13, 1], none⟩, ⟨[4, 5], some 2⟩]⟩

theorem row05_checked :
    checkBadChain row05.initial row05.tail = true := by
  decide +kernel

/-- Saved negative index 292. -/
def row06 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨176, by decide⟩

theorem row06_checked :
    checkBadChain row06.initial row06.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨176, by decide⟩

/-- Saved negative index 293. -/
def row07 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨38, by decide⟩

theorem row07_checked :
    checkBadChain row07.initial row07.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨38, by decide⟩

/-- Saved negative index 294. -/
def row08 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨89, by decide⟩

theorem row08_checked :
    checkBadChain row08.initial row08.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨89, by decide⟩

/-- Saved negative index 295. -/
def row09 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨54, by decide⟩

theorem row09_checked :
    checkBadChain row09.initial row09.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨54, by decide⟩

/-- Saved negative index 296. -/
def row10 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨90, by decide⟩

theorem row10_checked :
    checkBadChain row10.initial row10.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨90, by decide⟩

/-- Saved negative index 297. -/
def row11 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨69, by decide⟩

theorem row11_checked :
    checkBadChain row11.initial row11.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨69, by decide⟩

/-- Saved negative index 298. -/
def row12 : NegativeWitness := ⟨⟨[10, 2], some 6⟩, [⟨[1, 3, 8], none⟩]⟩

theorem row12_checked :
    checkBadChain row12.initial row12.tail = true := by
  decide +kernel

/-- Saved negative index 299. -/
def row13 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨4, by decide⟩

theorem row13_checked :
    checkBadChain row13.initial row13.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨4, by decide⟩

/-- Saved negative index 300. -/
def row14 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨87, by decide⟩

theorem row14_checked :
    checkBadChain row14.initial row14.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨87, by decide⟩

/-- Saved negative index 301. -/
def row15 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨22, by decide⟩

theorem row15_checked :
    checkBadChain row15.initial row15.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨22, by decide⟩

/-- Saved negative index 302. -/
def row16 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨85, by decide⟩

theorem row16_checked :
    checkBadChain row16.initial row16.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨85, by decide⟩

/-- Saved negative index 303. -/
def row17 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨74, by decide⟩

theorem row17_checked :
    checkBadChain row17.initial row17.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨74, by decide⟩

/-- Saved negative index 304. -/
def row18 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨72, by decide⟩

theorem row18_checked :
    checkBadChain row18.initial row18.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨72, by decide⟩

/-- Saved negative index 305. -/
def row19 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨80, by decide⟩

theorem row19_checked :
    checkBadChain row19.initial row19.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨80, by decide⟩

/-- Saved negative index 306. -/
def row20 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨83, by decide⟩

theorem row20_checked :
    checkBadChain row20.initial row20.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨83, by decide⟩

/-- Saved negative index 307. -/
def row21 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨71, by decide⟩

theorem row21_checked :
    checkBadChain row21.initial row21.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨71, by decide⟩

/-- Saved negative index 308. -/
def row22 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨37, by decide⟩

theorem row22_checked :
    checkBadChain row22.initial row22.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨37, by decide⟩

/-- Saved negative index 309. -/
def row23 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨75, by decide⟩

theorem row23_checked :
    checkBadChain row23.initial row23.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨75, by decide⟩

def rows : List NegativeWitness := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23]

def savedWords : List Word := [⟨[1], some 8⟩, ⟨[1], some 10⟩, ⟨[1], some 12⟩, ⟨[1], some 14⟩, ⟨[1], some 16⟩, ⟨[1], some 18⟩, ⟨[1], none⟩, ⟨[10, 10], none⟩, ⟨[10, 11], some 14⟩, ⟨[10, 11, 10], none⟩, ⟨[10, 13], none⟩, ⟨[10, 14], some 14⟩, ⟨[10, 2], some 6⟩, ⟨[10, 2], none⟩, ⟨[10, 3], some 10⟩, ⟨[10, 3, 2], none⟩, ⟨[10, 4, 11], some 14⟩, ⟨[10, 6], some 0⟩, ⟨[10, 6], some 10⟩, ⟨[10, 6], some 14⟩, ⟨[10, 6], none⟩, ⟨[10, 6, 1, 7, 11, 10], none⟩, ⟨[10, 6, 10], none⟩, ⟨[10, 6, 11], some 14⟩]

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
end Agent104.DFASafety.NativeSamples.Negative013
