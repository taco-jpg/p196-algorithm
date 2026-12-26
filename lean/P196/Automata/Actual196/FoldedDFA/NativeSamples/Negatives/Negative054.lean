import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core
import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.Checks

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Negative054
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved negative index 1195. -/
def row00 : NegativeWitness := ⟨⟨[6, 9], some 2⟩, []⟩

theorem row00_checked :
    checkBadChain row00.initial row00.tail = true := by
  decide +kernel

/-- Saved negative index 1196. -/
def row01 : NegativeWitness := ⟨⟨[6, 9], some 4⟩, []⟩

theorem row01_checked :
    checkBadChain row01.initial row01.tail = true := by
  decide +kernel

/-- Saved negative index 1197. -/
def row02 : NegativeWitness := ⟨⟨[6, 9], some 6⟩, []⟩

theorem row02_checked :
    checkBadChain row02.initial row02.tail = true := by
  decide +kernel

/-- Saved negative index 1198. -/
def row03 : NegativeWitness := ⟨⟨[6, 9], some 10⟩, [⟨[13, 9], some 0⟩, ⟨[4, 3, 10], none⟩, ⟨[8, 7, 1], none⟩]⟩

theorem row03_checked :
    checkBadChain row03.initial row03.tail = true := by
  decide +kernel

/-- Saved negative index 1199. -/
def row04 : NegativeWitness := ⟨⟨[6, 9], some 14⟩, [⟨[13, 9], some 8⟩, ⟨[4, 3, 18], none⟩, ⟨[8, 7, 17], none⟩, ⟨[16, 15, 15], none⟩, ⟨[7, 13, 12], some 12⟩, ⟨[15, 7, 6], some 6⟩, ⟨[6, 13, 13, 12], none⟩, ⟨[13, 7, 8, 6], none⟩, ⟨[4, 11, 15, 14], some 12⟩, ⟨[9, 3, 12, 10], some 6⟩, ⟨[18, 7, 5, 1], some 14⟩, ⟨[9, 16, 12, 6, 6], none⟩, ⟨[10, 6, 10, 9, 12], some 12⟩, ⟨[1, 7, 7, 1, 3, 6], none⟩]⟩

theorem row04_checked :
    checkBadChain row04.initial row04.tail = true := by
  decide +kernel

/-- Saved negative index 1200. -/
def row05 : NegativeWitness := ⟨⟨[6, 9], none⟩, []⟩

theorem row05_checked :
    checkBadChain row05.initial row05.tail = true := by
  decide +kernel

/-- Saved negative index 1201. -/
def row06 : NegativeWitness := ⟨⟨[6, 9, 0], none⟩, []⟩

theorem row06_checked :
    checkBadChain row06.initial row06.tail = true := by
  decide +kernel

/-- Saved negative index 1202. -/
def row07 : NegativeWitness := ⟨⟨[6, 9, 4], none⟩, []⟩

theorem row07_checked :
    checkBadChain row07.initial row07.tail = true := by
  decide +kernel

/-- Saved negative index 1203. -/
def row08 : NegativeWitness := ⟨⟨[6, 9, 7], none⟩, []⟩

theorem row08_checked :
    checkBadChain row08.initial row08.tail = true := by
  decide +kernel

/-- Saved negative index 1204. -/
def row09 : NegativeWitness := ⟨⟨[6, 9, 9], none⟩, []⟩

theorem row09_checked :
    checkBadChain row09.initial row09.tail = true := by
  decide +kernel

/-- Saved negative index 1205. -/
def row10 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨143, by decide⟩

theorem row10_checked :
    checkBadChain row10.initial row10.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨143, by decide⟩

/-- Saved negative index 1206. -/
def row11 : NegativeWitness := ⟨⟨[6], some 2⟩, []⟩

theorem row11_checked :
    checkBadChain row11.initial row11.tail = true := by
  decide +kernel

/-- Saved negative index 1207. -/
def row12 : NegativeWitness := ⟨⟨[6], some 4⟩, []⟩

theorem row12_checked :
    checkBadChain row12.initial row12.tail = true := by
  decide +kernel

/-- Saved negative index 1208. -/
def row13 : NegativeWitness := ⟨⟨[6], some 6⟩, []⟩

theorem row13_checked :
    checkBadChain row13.initial row13.tail = true := by
  decide +kernel

/-- Saved negative index 1209. -/
def row14 : NegativeWitness := ⟨⟨[6], some 8⟩, []⟩

theorem row14_checked :
    checkBadChain row14.initial row14.tail = true := by
  decide +kernel

/-- Saved negative index 1210. -/
def row15 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨124, by decide⟩

theorem row15_checked :
    checkBadChain row15.initial row15.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨124, by decide⟩

/-- Saved negative index 1211. -/
def row16 : NegativeWitness := ⟨⟨[6], some 12⟩, [⟨[13], some 4⟩, ⟨[4, 8], none⟩]⟩

theorem row16_checked :
    checkBadChain row16.initial row16.tail = true := by
  decide +kernel

/-- Saved negative index 1212. -/
def row17 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨160, by decide⟩

theorem row17_checked :
    checkBadChain row17.initial row17.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨160, by decide⟩

/-- Saved negative index 1213. -/
def row18 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨158, by decide⟩

theorem row18_checked :
    checkBadChain row18.initial row18.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨158, by decide⟩

/-- Saved negative index 1214. -/
def row19 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨157, by decide⟩

theorem row19_checked :
    checkBadChain row19.initial row19.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨157, by decide⟩

/-- Saved negative index 1215. -/
def row20 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨163, by decide⟩

theorem row20_checked :
    checkBadChain row20.initial row20.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨163, by decide⟩

/-- Saved negative index 1216. -/
def row21 : NegativeWitness := ⟨⟨[7, 0], some 4⟩, []⟩

theorem row21_checked :
    checkBadChain row21.initial row21.tail = true := by
  decide +kernel

/-- Saved negative index 1217. -/
def row22 : NegativeWitness := ⟨⟨[7, 0], some 6⟩, []⟩

theorem row22_checked :
    checkBadChain row22.initial row22.tail = true := by
  decide +kernel

/-- Saved negative index 1218. -/
def row23 : NegativeWitness := ⟨⟨[7, 0], some 14⟩, [⟨[14, 1], some 8⟩, ⟨[5, 6, 9], none⟩]⟩

theorem row23_checked :
    checkBadChain row23.initial row23.tail = true := by
  decide +kernel

def rows : List NegativeWitness := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23]

def savedWords : List Word := [⟨[6, 9], some 2⟩, ⟨[6, 9], some 4⟩, ⟨[6, 9], some 6⟩, ⟨[6, 9], some 10⟩, ⟨[6, 9], some 14⟩, ⟨[6, 9], none⟩, ⟨[6, 9, 0], none⟩, ⟨[6, 9, 4], none⟩, ⟨[6, 9, 7], none⟩, ⟨[6, 9, 9], none⟩, ⟨[6], some 0⟩, ⟨[6], some 2⟩, ⟨[6], some 4⟩, ⟨[6], some 6⟩, ⟨[6], some 8⟩, ⟨[6], some 10⟩, ⟨[6], some 12⟩, ⟨[6], some 14⟩, ⟨[6], some 16⟩, ⟨[6], some 18⟩, ⟨[6], none⟩, ⟨[7, 0], some 4⟩, ⟨[7, 0], some 6⟩, ⟨[7, 0], some 14⟩]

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
end Agent104.DFASafety.NativeSamples.Negative054
