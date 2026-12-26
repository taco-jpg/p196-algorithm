import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core
import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.Checks

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Negative008
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved negative index 166. -/
def row00 : NegativeWitness := ⟨⟨[1, 3], some 4⟩, []⟩

theorem row00_checked :
    checkBadChain row00.initial row00.tail = true := by
  decide +kernel

/-- Saved negative index 167. -/
def row01 : NegativeWitness := ⟨⟨[1, 3], some 8⟩, []⟩

theorem row01_checked :
    checkBadChain row01.initial row01.tail = true := by
  decide +kernel

/-- Saved negative index 168. -/
def row02 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨137, by decide⟩

theorem row02_checked :
    checkBadChain row02.initial row02.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨137, by decide⟩

/-- Saved negative index 169. -/
def row03 : NegativeWitness := ⟨⟨[1, 3], some 14⟩, [⟨[2, 7], some 8⟩]⟩

theorem row03_checked :
    checkBadChain row03.initial row03.tail = true := by
  decide +kernel

/-- Saved negative index 170. -/
def row04 : NegativeWitness := ⟨⟨[1, 3], some 16⟩, [⟨[2, 7], some 12⟩, ⟨[4, 15], some 4⟩, ⟨[9, 10], some 10⟩, ⟨[10, 0, 2], none⟩, ⟨[1, 1, 2], some 4⟩]⟩

theorem row04_checked :
    checkBadChain row04.initial row04.tail = true := by
  decide +kernel

/-- Saved negative index 171. -/
def row05 : NegativeWitness := ⟨⟨[1, 3], some 18⟩, [⟨[2, 7], some 16⟩, ⟨[4, 15], some 12⟩, ⟨[9, 11], some 6⟩, ⟨[10, 1, 8], none⟩, ⟨[1, 2, 9], some 16⟩, ⟨[2, 5, 9], some 12⟩, ⟨[4, 11, 9], some 4⟩, ⟨[9, 2, 9], some 10⟩, ⟨[18, 5, 9], some 0⟩, ⟨[9, 14, 14, 9], none⟩, ⟨[10, 4, 10, 5], some 0⟩, ⟨[1, 5, 5, 6, 5], none⟩]⟩

theorem row05_checked :
    checkBadChain row05.initial row05.tail = true := by
  decide +kernel

/-- Saved negative index 172. -/
def row06 : NegativeWitness := ⟨⟨[1, 3], none⟩, []⟩

theorem row06_checked :
    checkBadChain row06.initial row06.tail = true := by
  decide +kernel

/-- Saved negative index 173. -/
def row07 : NegativeWitness := ⟨⟨[1, 3, 1], none⟩, []⟩

theorem row07_checked :
    checkBadChain row07.initial row07.tail = true := by
  decide +kernel

/-- Saved negative index 174. -/
def row08 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨31, by decide⟩

theorem row08_checked :
    checkBadChain row08.initial row08.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨31, by decide⟩

/-- Saved negative index 175. -/
def row09 : NegativeWitness := ⟨⟨[1, 3, 3], some 0⟩, []⟩

theorem row09_checked :
    checkBadChain row09.initial row09.tail = true := by
  decide +kernel

/-- Saved negative index 176. -/
def row10 : NegativeWitness := ⟨⟨[1, 3, 3], none⟩, []⟩

theorem row10_checked :
    checkBadChain row10.initial row10.tail = true := by
  decide +kernel

/-- Saved negative index 177. -/
def row11 : NegativeWitness := ⟨⟨[1, 3, 4], some 2⟩, []⟩

theorem row11_checked :
    checkBadChain row11.initial row11.tail = true := by
  decide +kernel

/-- Saved negative index 178. -/
def row12 : NegativeWitness := ⟨⟨[1, 3, 5], some 0⟩, []⟩

theorem row12_checked :
    checkBadChain row12.initial row12.tail = true := by
  decide +kernel

/-- Saved negative index 179. -/
def row13 : NegativeWitness := ⟨⟨[1, 3, 5], none⟩, []⟩

theorem row13_checked :
    checkBadChain row13.initial row13.tail = true := by
  decide +kernel

/-- Saved negative index 180. -/
def row14 : NegativeWitness := ⟨⟨[1, 3, 6], some 0⟩, []⟩

theorem row14_checked :
    checkBadChain row14.initial row14.tail = true := by
  decide +kernel

/-- Saved negative index 181. -/
def row15 : NegativeWitness := ⟨⟨[1, 3, 6], some 2⟩, []⟩

theorem row15_checked :
    checkBadChain row15.initial row15.tail = true := by
  decide +kernel

/-- Saved negative index 182. -/
def row16 : NegativeWitness := ⟨⟨[1, 3, 6], none⟩, []⟩

theorem row16_checked :
    checkBadChain row16.initial row16.tail = true := by
  decide +kernel

/-- Saved negative index 183. -/
def row17 : NegativeWitness := ⟨⟨[1, 3, 7], none⟩, []⟩

theorem row17_checked :
    checkBadChain row17.initial row17.tail = true := by
  decide +kernel

/-- Saved negative index 184. -/
def row18 : NegativeWitness := ⟨⟨[1, 4], some 0⟩, []⟩

theorem row18_checked :
    checkBadChain row18.initial row18.tail = true := by
  decide +kernel

/-- Saved negative index 185. -/
def row19 : NegativeWitness := ⟨⟨[1, 4], some 2⟩, []⟩

theorem row19_checked :
    checkBadChain row19.initial row19.tail = true := by
  decide +kernel

/-- Saved negative index 186. -/
def row20 : NegativeWitness := ⟨⟨[1, 4], some 4⟩, []⟩

theorem row20_checked :
    checkBadChain row20.initial row20.tail = true := by
  decide +kernel

/-- Saved negative index 187. -/
def row21 : NegativeWitness := ⟨⟨[1, 4], some 6⟩, []⟩

theorem row21_checked :
    checkBadChain row21.initial row21.tail = true := by
  decide +kernel

/-- Saved negative index 188. -/
def row22 : NegativeWitness := ⟨⟨[1, 4], some 10⟩, [⟨[2, 9], some 0⟩]⟩

theorem row22_checked :
    checkBadChain row22.initial row22.tail = true := by
  decide +kernel

/-- Saved negative index 189. -/
def row23 : NegativeWitness := ⟨⟨[1, 4], some 12⟩, [⟨[2, 9], some 4⟩]⟩

theorem row23_checked :
    checkBadChain row23.initial row23.tail = true := by
  decide +kernel

def rows : List NegativeWitness := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23]

def savedWords : List Word := [⟨[1, 3], some 4⟩, ⟨[1, 3], some 8⟩, ⟨[1, 3], some 10⟩, ⟨[1, 3], some 14⟩, ⟨[1, 3], some 16⟩, ⟨[1, 3], some 18⟩, ⟨[1, 3], none⟩, ⟨[1, 3, 1], none⟩, ⟨[1, 3, 2], none⟩, ⟨[1, 3, 3], some 0⟩, ⟨[1, 3, 3], none⟩, ⟨[1, 3, 4], some 2⟩, ⟨[1, 3, 5], some 0⟩, ⟨[1, 3, 5], none⟩, ⟨[1, 3, 6], some 0⟩, ⟨[1, 3, 6], some 2⟩, ⟨[1, 3, 6], none⟩, ⟨[1, 3, 7], none⟩, ⟨[1, 4], some 0⟩, ⟨[1, 4], some 2⟩, ⟨[1, 4], some 4⟩, ⟨[1, 4], some 6⟩, ⟨[1, 4], some 10⟩, ⟨[1, 4], some 12⟩]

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
end Agent104.DFASafety.NativeSamples.Negative008
