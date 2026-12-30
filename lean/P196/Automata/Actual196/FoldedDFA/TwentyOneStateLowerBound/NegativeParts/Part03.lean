import P196.Automata.Actual196.FoldedDFA.FinitePrefixCertificate.Certificate

/-! Exact saved finite evidence for the compact twenty-state contradiction.
The final palindrome is omitted: its predecessor supplies the forbidden word. -/
namespace Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part03
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Compact saved negative index 63. -/
def row63 : NegativeWitness := ⟨⟨[9], some 4⟩, []⟩

theorem row63_checked :
    checkBadChain row63.initial row63.tail = true := by
  decide +kernel

/-- Compact saved negative index 64. -/
def row64 : NegativeWitness := ⟨⟨[4], some 4⟩, []⟩

theorem row64_checked :
    checkBadChain row64.initial row64.tail = true := by
  decide +kernel

/-- Compact saved negative index 65. -/
def row65 : NegativeWitness := ⟨⟨[6], some 4⟩, []⟩

theorem row65_checked :
    checkBadChain row65.initial row65.tail = true := by
  decide +kernel

/-- Compact saved negative index 66. -/
def row66 : NegativeWitness := ⟨⟨[7], some 4⟩, []⟩

theorem row66_checked :
    checkBadChain row66.initial row66.tail = true := by
  decide +kernel

/-- Compact saved negative index 67. -/
def row67 : NegativeWitness := ⟨⟨[15], some 4⟩, [⟨[6, 10], none⟩, ⟨[13, 1], none⟩, ⟨[4, 5], some 2⟩]⟩

theorem row67_checked :
    checkBadChain row67.initial row67.tail = true := by
  decide +kernel

/-- Compact saved negative index 68. -/
def row68 : NegativeWitness := ⟨⟨[1], some 4⟩, []⟩

theorem row68_checked :
    checkBadChain row68.initial row68.tail = true := by
  decide +kernel

/-- Compact saved negative index 69. -/
def row69 : NegativeWitness := ⟨⟨[4, 11], some 4⟩, [⟨[9, 2], some 10⟩, ⟨[18, 5], some 0⟩, ⟨[9, 14, 5], none⟩, ⟨[10, 4, 10], some 10⟩, ⟨[1, 5, 5, 2], none⟩]⟩

theorem row69_checked :
    checkBadChain row69.initial row69.tail = true := by
  decide +kernel

/-- Compact saved negative index 70. -/
def row70 : NegativeWitness := ⟨⟨[9, 16], some 4⟩, [⟨[10, 6, 11], none⟩, ⟨[1, 7, 8], some 4⟩]⟩

theorem row70_checked :
    checkBadChain row70.initial row70.tail = true := by
  decide +kernel

/-- Compact saved negative index 71. -/
def row71 : NegativeWitness := ⟨⟨[5], some 4⟩, []⟩

theorem row71_checked :
    checkBadChain row71.initial row71.tail = true := by
  decide +kernel

/-- Compact saved negative index 72. -/
def row72 : NegativeWitness := ⟨⟨[6, 13], some 4⟩, [⟨[13, 6], some 10⟩, ⟨[4, 10, 7], none⟩, ⟨[9, 0, 15], none⟩, ⟨[18, 1, 11], none⟩, ⟨[9, 10, 3], some 4⟩, ⟨[10, 0, 4, 7], none⟩, ⟨[1, 1, 4, 11], some 14⟩, ⟨[2, 2, 9, 3], some 10⟩, ⟨[4, 4, 18, 7], some 0⟩, ⟨[8, 9, 16, 15], some 0⟩, ⟨[17, 9, 13, 11], some 2⟩, ⟨[8, 8, 4, 6, 4], none⟩]⟩

theorem row72_checked :
    checkBadChain row72.initial row72.tail = true := by
  decide +kernel

/-- Compact saved negative index 73. -/
def row73 : NegativeWitness := ⟨⟨[13, 11], none⟩, [⟨[4, 6], some 4⟩]⟩

theorem row73_checked :
    checkBadChain row73.initial row73.tail = true := by
  decide +kernel

def rows : List NegativeWitness := [row63, row64, row65, row66, row67, row68, row69, row70, row71, row72, row73]

theorem rows_checked :
    ∀ r ∈ rows, checkBadChain r.initial r.tail = true := by
  intro r hr
  change r ∈ [row63, row64, row65, row66, row67, row68, row69, row70, row71, row72, row73] at hr
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row63_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row64_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row65_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row66_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row67_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row68_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row69_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row70_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row71_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row72_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row73_checked
  cases hr

#print axioms rows_checked
end Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part03
