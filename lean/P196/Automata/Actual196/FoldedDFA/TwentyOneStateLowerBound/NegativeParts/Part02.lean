import P196.Automata.Actual196.FoldedDFA.FinitePrefixCertificate.Certificate

/-! Exact saved finite evidence for the compact twenty-state contradiction.
The final palindrome is omitted: its predecessor supplies the forbidden word. -/
namespace Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part02
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Compact saved negative index 39. -/
def row39 : NegativeWitness := ⟨⟨[13, 3, 2], none⟩, [⟨[4, 7, 5], some 4⟩]⟩

theorem row39_checked :
    checkBadChain row39.initial row39.tail = true := by
  decide +kernel

/-- Compact saved negative index 40. -/
def row40 : NegativeWitness := ⟨⟨[13, 10], none⟩, [⟨[4, 5], some 2⟩]⟩

theorem row40_checked :
    checkBadChain row40.initial row40.tail = true := by
  decide +kernel

/-- Compact saved negative index 42. -/
def row42 : NegativeWitness := ⟨⟨[13, 14], some 14⟩, [⟨[4, 9, 10], none⟩, ⟨[9, 9, 1], none⟩]⟩

theorem row42_checked :
    checkBadChain row42.initial row42.tail = true := by
  decide +kernel

/-- Compact saved negative index 43. -/
def row43 : NegativeWitness := ⟨⟨[13, 6, 14], some 14⟩, [⟨[4, 10, 11, 10], none⟩, ⟨[9, 1, 4, 2], none⟩]⟩

theorem row43_checked :
    checkBadChain row43.initial row43.tail = true := by
  decide +kernel

/-- Compact saved negative index 46. -/
def row46 : NegativeWitness := ⟨⟨[13], some 0⟩, [⟨[4, 4], none⟩]⟩

theorem row46_checked :
    checkBadChain row46.initial row46.tail = true := by
  decide +kernel

/-- Compact saved negative index 50. -/
def row50 : NegativeWitness := ⟨⟨[13], some 16⟩, [⟨[4, 11], none⟩, ⟨[9, 3], none⟩]⟩

theorem row50_checked :
    checkBadChain row50.initial row50.tail = true := by
  decide +kernel

/-- Compact saved negative index 51. -/
def row51 : NegativeWitness := ⟨⟨[13], some 14⟩, [⟨[4, 9], none⟩]⟩

theorem row51_checked :
    checkBadChain row51.initial row51.tail = true := by
  decide +kernel

/-- Compact saved negative index 54. -/
def row54 : NegativeWitness := ⟨⟨[2, 15, 3], some 4⟩, [⟨[5, 10, 7], some 8⟩, ⟨[11, 0, 15], some 16⟩, ⟨[2, 2, 6, 13], none⟩, ⟨[4, 4, 13, 7], none⟩, ⟨[8, 9, 6, 15], none⟩, ⟨[16, 18, 13, 11], none⟩, ⟨[7, 16, 13, 6], some 4⟩, ⟨[15, 13, 7, 13], some 8⟩, ⟨[6, 10, 11, 11, 12], none⟩, ⟨[13, 1, 4, 4, 6], none⟩, ⟨[4, 5, 5, 8, 10], some 12⟩, ⟨[8, 10, 10, 17, 1], some 6⟩, ⟨[17, 1, 2, 15, 3], some 12⟩, ⟨[8, 9, 3, 8, 9, 6], none⟩]⟩

theorem row54_checked :
    checkBadChain row54.initial row54.tail = true := by
  decide +kernel

/-- Compact saved negative index 55. -/
def row55 : NegativeWitness := ⟨⟨[2, 15], some 4⟩, [⟨[5, 10], some 10⟩, ⟨[11, 1], some 2⟩, ⟨[2, 3, 3], none⟩]⟩

theorem row55_checked :
    checkBadChain row55.initial row55.tail = true := by
  decide +kernel

/-- Compact saved negative index 56. -/
def row56 : NegativeWitness := ⟨⟨[1, 7, 11], some 4⟩, [⟨[2, 15, 2], some 10⟩, ⟨[5, 10, 6], some 0⟩, ⟨[11, 0, 13], some 0⟩, ⟨[2, 2, 4, 4], none⟩]⟩

theorem row56_checked :
    checkBadChain row56.initial row56.tail = true := by
  decide +kernel

/-- Compact saved negative index 57. -/
def row57 : NegativeWitness := ⟨⟨[1, 7], some 4⟩, []⟩

theorem row57_checked :
    checkBadChain row57.initial row57.tail = true := by
  decide +kernel

/-- Compact saved negative index 58. -/
def row58 : NegativeWitness := ⟨⟨[10, 6], some 4⟩, [⟨[1, 7, 10], none⟩, ⟨[2, 15, 1], none⟩, ⟨[5, 10, 3], none⟩, ⟨[11, 0, 7], none⟩, ⟨[2, 2, 7], some 14⟩, ⟨[4, 4, 15], some 8⟩, ⟨[8, 9, 10], some 18⟩, ⟨[17, 9, 1], some 18⟩, ⟨[8, 7, 11, 10], none⟩, ⟨[16, 15, 3, 2], none⟩, ⟨[7, 13, 9, 5], some 4⟩, ⟨[15, 6, 9, 11], some 8⟩, ⟨[6, 12, 16, 1, 10], none⟩, ⟨[13, 5, 13, 4, 1], none⟩, ⟨[4, 9, 9, 8, 5], some 2⟩]⟩

theorem row58_checked :
    checkBadChain row58.initial row58.tail = true := by
  decide +kernel

/-- Compact saved negative index 59. -/
def row59 : NegativeWitness := ⟨⟨[10], some 4⟩, [⟨[1, 5], none⟩]⟩

theorem row59_checked :
    checkBadChain row59.initial row59.tail = true := by
  decide +kernel

/-- Compact saved negative index 60. -/
def row60 : NegativeWitness := ⟨⟨[18], some 4⟩, [⟨[9, 13], none⟩, ⟨[10, 3], some 8⟩, ⟨[1, 4, 11], none⟩, ⟨[2, 9, 3], none⟩]⟩

theorem row60_checked :
    checkBadChain row60.initial row60.tail = true := by
  decide +kernel

/-- Compact saved negative index 61. -/
def row61 : NegativeWitness := ⟨⟨[], some 4⟩, []⟩

theorem row61_checked :
    checkBadChain row61.initial row61.tail = true := by
  decide +kernel

/-- Compact saved negative index 62. -/
def row62 : NegativeWitness := ⟨⟨[9, 3], some 4⟩, []⟩

theorem row62_checked :
    checkBadChain row62.initial row62.tail = true := by
  decide +kernel

def rows : List NegativeWitness := [row39, row40, row42, row43, row46, row50, row51, row54, row55, row56, row57, row58, row59, row60, row61, row62]

theorem rows_checked :
    ∀ r ∈ rows, checkBadChain r.initial r.tail = true := by
  intro r hr
  change r ∈ [row39, row40, row42, row43, row46, row50, row51, row54, row55, row56, row57, row58, row59, row60, row61, row62] at hr
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row39_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row40_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row42_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row43_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row46_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row50_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row51_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row54_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row55_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row56_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row57_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row58_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row59_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row60_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row61_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row62_checked
  cases hr

#print axioms rows_checked
end Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part02
