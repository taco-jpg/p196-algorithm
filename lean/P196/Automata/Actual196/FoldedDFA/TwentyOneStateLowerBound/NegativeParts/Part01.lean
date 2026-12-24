import P196.Automata.Actual196.FoldedDFA.FinitePrefixCertificate.Certificate

/-! Exact saved finite evidence for the compact twenty-state contradiction.
The final palindrome is omitted: its predecessor supplies the forbidden word. -/
namespace Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part01
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Compact saved negative index 0. -/
def row00 : NegativeWitness := ⟨⟨[6, 13, 2], none⟩, [⟨[13, 6, 5], none⟩, ⟨[4, 10, 11], some 10⟩, ⟨[9, 1, 4], some 2⟩]⟩

theorem row00_checked :
    checkBadChain row00.initial row00.tail = true := by
  decide +kernel

/-- Compact saved negative index 2. -/
def row02 : NegativeWitness := ⟨⟨[6, 13, 10], none⟩, [⟨[13, 7, 2], none⟩, ⟨[4, 11, 9], some 4⟩, ⟨[9, 2, 9], some 10⟩, ⟨[18, 5, 9], some 0⟩, ⟨[9, 14, 14, 9], none⟩, ⟨[10, 4, 10, 5], some 0⟩, ⟨[1, 5, 5, 6, 5], none⟩]⟩

theorem row02_checked :
    checkBadChain row02.initial row02.tail = true := by
  decide +kernel

/-- Compact saved negative index 7. -/
def row07 : NegativeWitness := ⟨⟨[6, 13, 7], some 18⟩, [⟨[13, 6, 16], some 16⟩, ⟨[4, 10, 13, 14], none⟩, ⟨[9, 1, 8, 10], none⟩, ⟨[18, 2, 17, 1], none⟩, ⟨[9, 11, 10, 9], some 2⟩, ⟨[10, 1, 3, 0, 12], none⟩, ⟨[1, 2, 4, 3, 3], some 6⟩]⟩

theorem row07_checked :
    checkBadChain row07.initial row07.tail = true := by
  decide +kernel

/-- Compact saved negative index 14. -/
def row14 : NegativeWitness := ⟨⟨[15], none⟩, [⟨[6], some 12⟩, ⟨[13], some 4⟩, ⟨[4, 8], none⟩]⟩

theorem row14_checked :
    checkBadChain row14.initial row14.tail = true := by
  decide +kernel

/-- Compact saved negative index 16. -/
def row16 : NegativeWitness := ⟨⟨[10, 6, 14], none⟩, [⟨[1, 7, 11], some 10⟩, ⟨[2, 15, 3], some 2⟩, ⟨[5, 10, 7], some 4⟩, ⟨[11, 0, 15], some 8⟩, ⟨[2, 2, 6, 14], none⟩, ⟨[4, 4, 13, 9], none⟩, ⟨[8, 9, 7, 0], none⟩]⟩

theorem row16_checked :
    checkBadChain row16.initial row16.tail = true := by
  decide +kernel

/-- Compact saved negative index 17. -/
def row17 : NegativeWitness := ⟨⟨[6, 13, 7], none⟩, [⟨[13, 6, 15], none⟩, ⟨[4, 10, 12], some 12⟩, ⟨[9, 1, 6], some 6⟩]⟩

theorem row17_checked :
    checkBadChain row17.initial row17.tail = true := by
  decide +kernel

/-- Compact saved negative index 19. -/
def row19 : NegativeWitness := ⟨⟨[4, 11, 2], none⟩, [⟨[9, 2, 5], none⟩]⟩

theorem row19_checked :
    checkBadChain row19.initial row19.tail = true := by
  decide +kernel

/-- Compact saved negative index 20. -/
def row20 : NegativeWitness := ⟨⟨[4, 11, 3, 2], none⟩, [⟨[9, 2, 7, 4], none⟩]⟩

theorem row20_checked :
    checkBadChain row20.initial row20.tail = true := by
  decide +kernel

/-- Compact saved negative index 22. -/
def row22 : NegativeWitness := ⟨⟨[4, 11, 11, 10], none⟩, [⟨[9, 3, 4, 2], none⟩]⟩

theorem row22_checked :
    checkBadChain row22.initial row22.tail = true := by
  decide +kernel

/-- Compact saved negative index 23. -/
def row23 : NegativeWitness := ⟨⟨[4, 11, 14], some 14⟩, [⟨[9, 3, 10], some 10⟩, ⟨[18, 7, 1], some 2⟩, ⟨[9, 16, 8, 3], none⟩, ⟨[10, 6, 15, 11], some 6⟩, ⟨[1, 7, 12, 8, 8], none⟩, ⟨[2, 15, 4, 17, 16], none⟩, ⟨[5, 10, 10, 15, 14], none⟩, ⟨[11, 1, 2, 12, 10], none⟩, ⟨[2, 3, 3, 5, 4], some 2⟩]⟩

theorem row23_checked :
    checkBadChain row23.initial row23.tail = true := by
  decide +kernel

/-- Compact saved negative index 27. -/
def row27 : NegativeWitness := ⟨⟨[4, 11], some 10⟩, [⟨[9, 3], some 2⟩]⟩

theorem row27_checked :
    checkBadChain row27.initial row27.tail = true := by
  decide +kernel

/-- Compact saved negative index 28. -/
def row28 : NegativeWitness := ⟨⟨[4, 11, 3], some 10⟩, [⟨[9, 2, 8], some 0⟩]⟩

theorem row28_checked :
    checkBadChain row28.initial row28.tail = true := by
  decide +kernel

/-- Compact saved negative index 29. -/
def row29 : NegativeWitness := ⟨⟨[4, 11], some 0⟩, [⟨[9, 2], some 2⟩]⟩

theorem row29_checked :
    checkBadChain row29.initial row29.tail = true := by
  decide +kernel

/-- Compact saved negative index 31. -/
def row31 : NegativeWitness := ⟨⟨[4, 11, 13], none⟩, [⟨[9, 3, 8], none⟩]⟩

theorem row31_checked :
    checkBadChain row31.initial row31.tail = true := by
  decide +kernel

/-- Compact saved negative index 37. -/
def row37 : NegativeWitness := ⟨⟨[4, 11], none⟩, [⟨[9, 3], none⟩]⟩

theorem row37_checked :
    checkBadChain row37.initial row37.tail = true := by
  decide +kernel

/-- Compact saved negative index 38. -/
def row38 : NegativeWitness := ⟨⟨[13, 2], none⟩, [⟨[4, 6], some 4⟩]⟩

theorem row38_checked :
    checkBadChain row38.initial row38.tail = true := by
  decide +kernel

def rows : List NegativeWitness := [row00, row02, row07, row14, row16, row17, row19, row20, row22, row23, row27, row28, row29, row31, row37, row38]

theorem rows_checked :
    ∀ r ∈ rows, checkBadChain r.initial r.tail = true := by
  intro r hr
  change r ∈ [row00, row02, row07, row14, row16, row17, row19, row20, row22, row23, row27, row28, row29, row31, row37, row38] at hr
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row00_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row02_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row07_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row14_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row16_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row17_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row19_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row20_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row22_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row23_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row27_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row28_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row29_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row31_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row37_checked
  rcases List.mem_cons.mp hr with h | hr
  · subst r
    exact row38_checked
  cases hr

#print axioms rows_checked
end Agent104.DFASafety.TwentyOneStateLowerBound.NegativeParts.Part01
