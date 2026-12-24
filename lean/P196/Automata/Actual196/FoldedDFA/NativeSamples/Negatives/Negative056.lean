import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core
import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.Checks

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Negative056
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved negative index 1243. -/
def row00 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨62, by decide⟩

theorem row00_checked :
    checkBadChain row00.initial row00.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨62, by decide⟩

/-- Saved negative index 1244. -/
def row01 : NegativeWitness := ⟨⟨[7, 12], some 0⟩, [⟨[15, 4], some 2⟩, ⟨[6, 10, 6], none⟩, ⟨[13, 0, 13], none⟩, ⟨[4, 4, 4], some 8⟩]⟩

theorem row01_checked :
    checkBadChain row01.initial row01.tail = true := by
  decide +kernel

/-- Saved negative index 1245. -/
def row02 : NegativeWitness := ⟨⟨[7, 12], some 2⟩, [⟨[15, 4], some 6⟩, ⟨[6, 10, 10], none⟩, ⟨[13, 1, 2], none⟩, ⟨[4, 5, 3], some 4⟩]⟩

theorem row02_checked :
    checkBadChain row02.initial row02.tail = true := by
  decide +kernel

/-- Saved negative index 1246. -/
def row03 : NegativeWitness := ⟨⟨[7, 12], some 6⟩, [⟨[15, 4], some 14⟩, ⟨[6, 10, 9], none⟩, ⟨[13, 1, 0], none⟩, ⟨[4, 5, 1], some 0⟩]⟩

theorem row03_checked :
    checkBadChain row03.initial row03.tail = true := by
  decide +kernel

/-- Saved negative index 1247. -/
def row04 : NegativeWitness := ⟨⟨[7, 12], some 14⟩, [⟨[15, 5], some 10⟩, ⟨[6, 11, 6], none⟩, ⟨[13, 2, 13], none⟩, ⟨[4, 6, 6], some 8⟩]⟩

theorem row04_checked :
    checkBadChain row04.initial row04.tail = true := by
  decide +kernel

/-- Saved negative index 1248. -/
def row05 : NegativeWitness := ⟨⟨[7, 12], none⟩, [⟨[15, 5], none⟩, ⟨[6, 11], some 10⟩, ⟨[13, 3], some 2⟩, ⟨[4, 7, 5], none⟩]⟩

theorem row05_checked :
    checkBadChain row05.initial row05.tail = true := by
  decide +kernel

/-- Saved negative index 1249. -/
def row06 : NegativeWitness := ⟨⟨[7, 13], none⟩, [⟨[15, 7], none⟩, ⟨[6, 13], some 14⟩, ⟨[13, 7], some 10⟩, ⟨[4, 11, 8], none⟩, ⟨[9, 2, 17], none⟩, ⟨[18, 5, 15], none⟩, ⟨[9, 14, 11], some 12⟩, ⟨[10, 4, 7, 5], none⟩, ⟨[1, 5, 11, 12], some 10⟩, ⟨[2, 11, 3, 6], some 2⟩, ⟨[5, 2, 7, 12], some 4⟩, ⟨[10, 4, 15, 4], some 10⟩, ⟨[1, 5, 10, 10, 5], none⟩, ⟨[2, 11, 1, 1, 11], none⟩, ⟨[5, 2, 3, 3, 3], none⟩]⟩

theorem row06_checked :
    checkBadChain row06.initial row06.tail = true := by
  decide +kernel

/-- Saved negative index 1250. -/
def row07 : NegativeWitness := ⟨⟨[7, 14], some 0⟩, [⟨[15, 8], some 2⟩, ⟨[6, 14, 10], none⟩, ⟨[13, 9, 2], none⟩, ⟨[4, 3, 12], some 4⟩, ⟨[8, 7, 4], some 10⟩, ⟨[16, 14, 9], some 0⟩, ⟨[7, 12, 4, 10], none⟩, ⟨[15, 4, 10, 1], none⟩, ⟨[6, 10, 5, 2], some 2⟩, ⟨[13, 0, 11, 4], some 4⟩, ⟨[4, 4, 2, 6, 8], none⟩]⟩

theorem row07_checked :
    checkBadChain row07.initial row07.tail = true := by
  decide +kernel

/-- Saved negative index 1251. -/
def row08 : NegativeWitness := ⟨⟨[7, 14], some 2⟩, [⟨[15, 8], some 6⟩, ⟨[6, 14, 14], none⟩, ⟨[13, 9, 10], none⟩, ⟨[4, 4, 1], some 2⟩]⟩

theorem row08_checked :
    checkBadChain row08.initial row08.tail = true := by
  decide +kernel

/-- Saved negative index 1252. -/
def row09 : NegativeWitness := ⟨⟨[7, 14], some 6⟩, [⟨[15, 8], some 14⟩, ⟨[6, 14, 13], none⟩, ⟨[13, 9, 8], none⟩, ⟨[4, 3, 18], some 16⟩, ⟨[8, 7, 17], some 14⟩, ⟨[16, 15, 15], some 10⟩, ⟨[7, 13, 12, 7], none⟩, ⟨[15, 7, 5, 15], none⟩, ⟨[6, 13, 12, 11], some 12⟩, ⟨[13, 7, 6, 4], some 6⟩, ⟨[4, 11, 13, 10, 10], none⟩, ⟨[9, 3, 8, 2, 2], none⟩]⟩

theorem row09_checked :
    checkBadChain row09.initial row09.tail = true := by
  decide +kernel

/-- Saved negative index 1253. -/
def row10 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨77, by decide⟩

theorem row10_checked :
    checkBadChain row10.initial row10.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨77, by decide⟩

/-- Saved negative index 1254. -/
def row11 : NegativeWitness := ⟨⟨[7, 14], some 18⟩, [⟨[15, 9], some 18⟩, ⟨[6, 6, 9], none⟩]⟩

theorem row11_checked :
    checkBadChain row11.initial row11.tail = true := by
  decide +kernel

/-- Saved negative index 1255. -/
def row12 : NegativeWitness := ⟨⟨[7, 14], none⟩, [⟨[15, 9], none⟩, ⟨[6, 6], some 0⟩]⟩

theorem row12_checked :
    checkBadChain row12.initial row12.tail = true := by
  decide +kernel

/-- Saved negative index 1256. -/
def row13 : NegativeWitness := ⟨⟨[7, 15], some 0⟩, [⟨[15, 10], some 2⟩, ⟨[6, 7, 3], none⟩]⟩

theorem row13_checked :
    checkBadChain row13.initial row13.tail = true := by
  decide +kernel

/-- Saved negative index 1257. -/
def row14 : NegativeWitness := ⟨⟨[7, 15], some 8⟩, [⟨[15, 10], some 18⟩, ⟨[6, 7, 10], none⟩, ⟨[12, 15, 1], none⟩, ⟨[3, 9, 7], some 2⟩]⟩

theorem row14_checked :
    checkBadChain row14.initial row14.tail = true := by
  decide +kernel

/-- Saved negative index 1258. -/
def row15 : NegativeWitness := ⟨⟨[7, 15], none⟩, [⟨[15, 11], none⟩, ⟨[6, 8], some 4⟩]⟩

theorem row15_checked :
    checkBadChain row15.initial row15.tail = true := by
  decide +kernel

/-- Saved negative index 1259. -/
def row16 : NegativeWitness := ⟨⟨[7, 16], some 0⟩, [⟨[15, 12], some 2⟩, ⟨[6, 9, 5], none⟩]⟩

theorem row16_checked :
    checkBadChain row16.initial row16.tail = true := by
  decide +kernel

def rows : List NegativeWitness := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16]

def savedWords : List Word := [⟨[7, 11, 10], none⟩, ⟨[7, 12], some 0⟩, ⟨[7, 12], some 2⟩, ⟨[7, 12], some 6⟩, ⟨[7, 12], some 14⟩, ⟨[7, 12], none⟩, ⟨[7, 13], none⟩, ⟨[7, 14], some 0⟩, ⟨[7, 14], some 2⟩, ⟨[7, 14], some 6⟩, ⟨[7, 14], some 14⟩, ⟨[7, 14], some 18⟩, ⟨[7, 14], none⟩, ⟨[7, 15], some 0⟩, ⟨[7, 15], some 8⟩, ⟨[7, 15], none⟩, ⟨[7, 16], some 0⟩]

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
end Agent104.DFASafety.NativeSamples.Negative056
