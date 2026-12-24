import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core
import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.Checks

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Negative010
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved negative index 214. -/
def row00 : NegativeWitness := ⟨⟨[1, 5, 5], none⟩, []⟩

theorem row00_checked :
    checkBadChain row00.initial row00.tail = true := by
  decide +kernel

/-- Saved negative index 215. -/
def row01 : NegativeWitness := ⟨⟨[1, 5, 7], some 0⟩, []⟩

theorem row01_checked :
    checkBadChain row01.initial row01.tail = true := by
  decide +kernel

/-- Saved negative index 216. -/
def row02 : NegativeWitness := ⟨⟨[1, 5, 7], none⟩, []⟩

theorem row02_checked :
    checkBadChain row02.initial row02.tail = true := by
  decide +kernel

/-- Saved negative index 217. -/
def row03 : NegativeWitness := ⟨⟨[1, 6], some 0⟩, []⟩

theorem row03_checked :
    checkBadChain row03.initial row03.tail = true := by
  decide +kernel

/-- Saved negative index 218. -/
def row04 : NegativeWitness := ⟨⟨[1, 6], some 2⟩, []⟩

theorem row04_checked :
    checkBadChain row04.initial row04.tail = true := by
  decide +kernel

/-- Saved negative index 219. -/
def row05 : NegativeWitness := ⟨⟨[1, 6], some 4⟩, []⟩

theorem row05_checked :
    checkBadChain row05.initial row05.tail = true := by
  decide +kernel

/-- Saved negative index 220. -/
def row06 : NegativeWitness := ⟨⟨[1, 6], some 8⟩, []⟩

theorem row06_checked :
    checkBadChain row06.initial row06.tail = true := by
  decide +kernel

/-- Saved negative index 221. -/
def row07 : NegativeWitness := ⟨⟨[1, 6], some 10⟩, [⟨[2, 13], some 0⟩, ⟨[5, 6], some 2⟩]⟩

theorem row07_checked :
    checkBadChain row07.initial row07.tail = true := by
  decide +kernel

/-- Saved negative index 222. -/
def row08 : NegativeWitness := ⟨⟨[1, 6], some 12⟩, [⟨[2, 13], some 4⟩, ⟨[5, 6], some 10⟩, ⟨[10, 13], some 0⟩, ⟨[1, 5, 4], none⟩]⟩

theorem row08_checked :
    checkBadChain row08.initial row08.tail = true := by
  decide +kernel

/-- Saved negative index 223. -/
def row09 : NegativeWitness := ⟨⟨[1, 6], some 14⟩, [⟨[2, 13], some 8⟩, ⟨[5, 6], some 18⟩, ⟨[10, 13], some 16⟩, ⟨[1, 5, 11], none⟩, ⟨[2, 11, 3], none⟩, ⟨[5, 2, 7], none⟩]⟩

theorem row09_checked :
    checkBadChain row09.initial row09.tail = true := by
  decide +kernel

/-- Saved negative index 224. -/
def row10 : NegativeWitness := ⟨⟨[1, 6], some 16⟩, [⟨[2, 13], some 12⟩, ⟨[5, 7], some 6⟩]⟩

theorem row10_checked :
    checkBadChain row10.initial row10.tail = true := by
  decide +kernel

/-- Saved negative index 225. -/
def row11 : NegativeWitness := ⟨⟨[1, 6], some 18⟩, [⟨[2, 13], some 16⟩, ⟨[5, 7], some 14⟩, ⟨[10, 15], some 8⟩, ⟨[1, 7, 14], none⟩, ⟨[2, 15, 9], none⟩, ⟨[5, 11, 0], none⟩, ⟨[11, 2, 1], none⟩, ⟨[2, 4, 3], some 2⟩]⟩

theorem row11_checked :
    checkBadChain row11.initial row11.tail = true := by
  decide +kernel

/-- Saved negative index 226. -/
def row12 : NegativeWitness := ⟨⟨[1, 6], none⟩, []⟩

theorem row12_checked :
    checkBadChain row12.initial row12.tail = true := by
  decide +kernel

/-- Saved negative index 227. -/
def row13 : NegativeWitness := ⟨⟨[1, 6, 7], none⟩, []⟩

theorem row13_checked :
    checkBadChain row13.initial row13.tail = true := by
  decide +kernel

/-- Saved negative index 228. -/
def row14 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨59, by decide⟩

theorem row14_checked :
    checkBadChain row14.initial row14.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨59, by decide⟩

/-- Saved negative index 229. -/
def row15 : NegativeWitness := ⟨⟨[1, 7], some 2⟩, []⟩

theorem row15_checked :
    checkBadChain row15.initial row15.tail = true := by
  decide +kernel

/-- Saved negative index 230. -/
def row16 : NegativeWitness := ⟨⟨[1, 7], some 4⟩, []⟩

theorem row16_checked :
    checkBadChain row16.initial row16.tail = true := by
  decide +kernel

/-- Saved negative index 231. -/
def row17 : NegativeWitness := ⟨⟨[1, 7], some 6⟩, []⟩

theorem row17_checked :
    checkBadChain row17.initial row17.tail = true := by
  decide +kernel

/-- Saved negative index 232. -/
def row18 : NegativeWitness := ⟨⟨[1, 7], some 8⟩, []⟩

theorem row18_checked :
    checkBadChain row18.initial row18.tail = true := by
  decide +kernel

/-- Saved negative index 233. -/
def row19 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨57, by decide⟩

theorem row19_checked :
    checkBadChain row19.initial row19.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨57, by decide⟩

/-- Saved negative index 234. -/
def row20 : NegativeWitness := ⟨⟨[1, 7], some 12⟩, [⟨[2, 15], some 4⟩, ⟨[5, 10], some 10⟩, ⟨[11, 1], some 2⟩, ⟨[2, 3, 3], none⟩]⟩

theorem row20_checked :
    checkBadChain row20.initial row20.tail = true := by
  decide +kernel

/-- Saved negative index 235. -/
def row21 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨65, by decide⟩

theorem row21_checked :
    checkBadChain row21.initial row21.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨65, by decide⟩

/-- Saved negative index 236. -/
def row22 : NegativeWitness := ⟨⟨[1, 7], some 16⟩, [⟨[2, 15], some 12⟩, ⟨[5, 11], some 6⟩, ⟨[11, 2], some 14⟩, ⟨[2, 4, 7], none⟩]⟩

theorem row22_checked :
    checkBadChain row22.initial row22.tail = true := by
  decide +kernel

/-- Saved negative index 237. -/
def row23 : NegativeWitness := ⟨⟨[1, 7], some 18⟩, [⟨[2, 15], some 16⟩, ⟨[5, 11], some 14⟩, ⟨[11, 3], some 10⟩, ⟨[2, 5, 4], none⟩]⟩

theorem row23_checked :
    checkBadChain row23.initial row23.tail = true := by
  decide +kernel

def rows : List NegativeWitness := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23]

def savedWords : List Word := [⟨[1, 5, 5], none⟩, ⟨[1, 5, 7], some 0⟩, ⟨[1, 5, 7], none⟩, ⟨[1, 6], some 0⟩, ⟨[1, 6], some 2⟩, ⟨[1, 6], some 4⟩, ⟨[1, 6], some 8⟩, ⟨[1, 6], some 10⟩, ⟨[1, 6], some 12⟩, ⟨[1, 6], some 14⟩, ⟨[1, 6], some 16⟩, ⟨[1, 6], some 18⟩, ⟨[1, 6], none⟩, ⟨[1, 6, 7], none⟩, ⟨[1, 7], some 0⟩, ⟨[1, 7], some 2⟩, ⟨[1, 7], some 4⟩, ⟨[1, 7], some 6⟩, ⟨[1, 7], some 8⟩, ⟨[1, 7], some 10⟩, ⟨[1, 7], some 12⟩, ⟨[1, 7], some 14⟩, ⟨[1, 7], some 16⟩, ⟨[1, 7], some 18⟩]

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
end Agent104.DFASafety.NativeSamples.Negative010
