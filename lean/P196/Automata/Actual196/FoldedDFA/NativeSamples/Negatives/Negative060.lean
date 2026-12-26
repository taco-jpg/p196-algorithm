import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core
import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.Checks

/-! Frozen saved evidence; no search. -/
namespace Agent104.DFASafety.NativeSamples.Negative060
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Saved negative index 1325. -/
def row00 : NegativeWitness := ⟨⟨[7, 8], some 6⟩, []⟩

theorem row00_checked :
    checkBadChain row00.initial row00.tail = true := by
  decide +kernel

/-- Saved negative index 1326. -/
def row01 : NegativeWitness := ⟨⟨[7, 8], some 8⟩, []⟩

theorem row01_checked :
    checkBadChain row01.initial row01.tail = true := by
  decide +kernel

/-- Saved negative index 1327. -/
def row02 : NegativeWitness := ⟨⟨[7, 8], some 10⟩, [⟨[14, 17], some 0⟩, ⟨[5, 13, 8], none⟩, ⟨[11, 6, 17], none⟩, ⟨[2, 8, 14], some 16⟩, ⟨[4, 17, 9], some 14⟩, ⟨[9, 15, 0], some 10⟩, ⟨[10, 5, 6, 1], none⟩, ⟨[1, 6, 11, 7], some 2⟩, ⟨[2, 13, 2, 15], some 4⟩, ⟨[5, 6, 6, 10], some 10⟩, ⟨[10, 12, 13, 1], some 2⟩, ⟨[1, 4, 7, 5, 3], none⟩]⟩

theorem row02_checked :
    checkBadChain row02.initial row02.tail = true := by
  decide +kernel

/-- Saved negative index 1328. -/
def row03 : NegativeWitness := ⟨⟨[7, 8], some 14⟩, [⟨[14, 17], some 8⟩, ⟨[5, 13, 16], none⟩, ⟨[11, 7, 14], none⟩, ⟨[2, 9, 12], some 10⟩, ⟨[5, 9, 5], some 2⟩]⟩

theorem row03_checked :
    checkBadChain row03.initial row03.tail = true := by
  decide +kernel

/-- Saved negative index 1329. -/
def row04 : NegativeWitness := ⟨⟨[7, 8], none⟩, []⟩

theorem row04_checked :
    checkBadChain row04.initial row04.tail = true := by
  decide +kernel

/-- Saved negative index 1330. -/
def row05 : NegativeWitness := ⟨⟨[7, 9], some 0⟩, []⟩

theorem row05_checked :
    checkBadChain row05.initial row05.tail = true := by
  decide +kernel

/-- Saved negative index 1331. -/
def row06 : NegativeWitness := ⟨⟨[7, 9], some 2⟩, []⟩

theorem row06_checked :
    checkBadChain row06.initial row06.tail = true := by
  decide +kernel

/-- Saved negative index 1332. -/
def row07 : NegativeWitness := ⟨⟨[7, 9], some 8⟩, []⟩

theorem row07_checked :
    checkBadChain row07.initial row07.tail = true := by
  decide +kernel

/-- Saved negative index 1333. -/
def row08 : NegativeWitness := ⟨⟨[7, 9], some 14⟩, [⟨[15, 9], some 8⟩, ⟨[6, 5, 18], none⟩, ⟨[12, 11, 17], none⟩, ⟨[3, 5, 10], some 16⟩, ⟨[6, 11, 1], some 14⟩, ⟨[13, 2, 4], some 8⟩, ⟨[4, 6, 6, 12], none⟩, ⟨[8, 12, 13, 5], none⟩, ⟨[17, 5, 7, 11], none⟩, ⟨[8, 13, 12, 9], some 4⟩, ⟨[17, 7, 5, 9], some 10⟩, ⟨[8, 15, 12, 15, 0], none⟩, ⟨[17, 11, 6, 11, 1], none⟩, ⟨[8, 10, 8, 8, 3], some 2⟩, ⟨[17, 0, 17, 16, 6], some 4⟩, ⟨[8, 8, 8, 15, 13, 10], none⟩, ⟨[16, 16, 17, 11, 8, 2], none⟩, ⟨[7, 14, 15, 10, 10, 10], some 4⟩, ⟨[15, 9, 12, 2, 2, 1], some 10⟩, ⟨[6, 6, 3, 5, 4, 3, 2], none⟩]⟩

theorem row08_checked :
    checkBadChain row08.initial row08.tail = true := by
  decide +kernel

/-- Saved negative index 1334. -/
def row09 : NegativeWitness := ⟨⟨[7, 9], some 16⟩, [⟨[15, 9], some 12⟩, ⟨[6, 6, 3], none⟩]⟩

theorem row09_checked :
    checkBadChain row09.initial row09.tail = true := by
  decide +kernel

/-- Saved negative index 1335. -/
def row10 : NegativeWitness := ⟨⟨[7, 9], some 18⟩, [⟨[15, 9], some 16⟩, ⟨[6, 6, 7], none⟩]⟩

theorem row10_checked :
    checkBadChain row10.initial row10.tail = true := by
  decide +kernel

/-- Saved negative index 1336. -/
def row11 : NegativeWitness := ⟨⟨[7, 9], none⟩, []⟩

theorem row11_checked :
    checkBadChain row11.initial row11.tail = true := by
  decide +kernel

/-- Saved negative index 1337. -/
def row12 : NegativeWitness := ⟨⟨[7, 9, 0], none⟩, []⟩

theorem row12_checked :
    checkBadChain row12.initial row12.tail = true := by
  decide +kernel

/-- Saved negative index 1338. -/
def row13 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨97, by decide⟩

theorem row13_checked :
    checkBadChain row13.initial row13.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨97, by decide⟩

/-- Saved negative index 1339. -/
def row14 : NegativeWitness := ⟨⟨[7], some 2⟩, []⟩

theorem row14_checked :
    checkBadChain row14.initial row14.tail = true := by
  decide +kernel

/-- Saved negative index 1340. -/
def row15 : NegativeWitness := ⟨⟨[7], some 4⟩, []⟩

theorem row15_checked :
    checkBadChain row15.initial row15.tail = true := by
  decide +kernel

/-- Saved negative index 1341. -/
def row16 : NegativeWitness := ⟨⟨[7], some 6⟩, []⟩

theorem row16_checked :
    checkBadChain row16.initial row16.tail = true := by
  decide +kernel

/-- Saved negative index 1342. -/
def row17 : NegativeWitness := ⟨⟨[7], some 8⟩, []⟩

theorem row17_checked :
    checkBadChain row17.initial row17.tail = true := by
  decide +kernel

/-- Saved negative index 1343. -/
def row18 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨125, by decide⟩

theorem row18_checked :
    checkBadChain row18.initial row18.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨125, by decide⟩

/-- Saved negative index 1344. -/
def row19 : NegativeWitness := ⟨⟨[7], some 12⟩, [⟨[15], some 4⟩, ⟨[6, 10], none⟩, ⟨[13, 1], none⟩, ⟨[4, 5], some 2⟩]⟩

theorem row19_checked :
    checkBadChain row19.initial row19.tail = true := by
  decide +kernel

/-- Saved negative index 1345. -/
def row20 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨166, by decide⟩

theorem row20_checked :
    checkBadChain row20.initial row20.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨166, by decide⟩

/-- Saved negative index 1346. -/
def row21 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨164, by decide⟩

theorem row21_checked :
    checkBadChain row21.initial row21.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨164, by decide⟩

/-- Saved negative index 1347. -/
def row22 : NegativeWitness := TwentyStateLowerBound.certificate.negative ⟨118, by decide⟩

theorem row22_checked :
    checkBadChain row22.initial row22.tail = true := by
  exact TwentyStateLowerBound.negative_transitions_checked ⟨118, by decide⟩

/-- Saved negative index 1348. -/
def row23 : NegativeWitness := ⟨⟨[8, 0], none⟩, []⟩

theorem row23_checked :
    checkBadChain row23.initial row23.tail = true := by
  decide +kernel

def rows : List NegativeWitness := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23]

def savedWords : List Word := [⟨[7, 8], some 6⟩, ⟨[7, 8], some 8⟩, ⟨[7, 8], some 10⟩, ⟨[7, 8], some 14⟩, ⟨[7, 8], none⟩, ⟨[7, 9], some 0⟩, ⟨[7, 9], some 2⟩, ⟨[7, 9], some 8⟩, ⟨[7, 9], some 14⟩, ⟨[7, 9], some 16⟩, ⟨[7, 9], some 18⟩, ⟨[7, 9], none⟩, ⟨[7, 9, 0], none⟩, ⟨[7], some 0⟩, ⟨[7], some 2⟩, ⟨[7], some 4⟩, ⟨[7], some 6⟩, ⟨[7], some 8⟩, ⟨[7], some 10⟩, ⟨[7], some 12⟩, ⟨[7], some 14⟩, ⟨[7], some 16⟩, ⟨[7], none⟩, ⟨[8, 0], none⟩]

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
end Agent104.DFASafety.NativeSamples.Negative060
