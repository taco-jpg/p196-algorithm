import P196.Direct196Nongrowth.TerminalNineGlobalFifth

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.TerminalTenNineNineFourthPhysical
open P196.Direct196Nongrowth.TerminalNineGlobalFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 5 ≤ N)
    (hg0 : g 0 = 10) (hg1 : g 1 = 9) (hg2 : g 2 = 9) (hg3 : g 3 = 9)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hD2 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 2 ≤ 9) :
    TerminalFourthMap g N ∧ NineOrdinaryFourth g N := by
  exact physical_terminal_nine_ordinary_fourth g N hg hN hg0 hg1 hg2 hg3 hcG hcE hcB hD2

example
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 5 ≤ N)
    (hg0 : g 0 = 10) (hg1 : g 1 = 9) (hg2 : g 2 = 9) (hg3 : g 3 = 9)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hD2 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 2 ≤ 9)
    (hD4 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 4 ≤ 9) :
    (TerminalFourthMap g N ∧ 4 ≤ g 4) ∧ NineOrdinaryFourth g N ∧
    g 4 ≠ 8 ∧ g 4 ≠ 12 ∧ g 4 ≠ 17 := by
  exact physical_terminal_nine_fifth_restrictions g N hg hN hg0 hg1 hg2 hg3 hcG hcE hcB hD2 hD4

#print axioms P196.Direct196Nongrowth.TerminalNineGlobalFifth.physical_terminal_nine_ordinary_fourth
#print axioms P196.Direct196Nongrowth.TerminalNineGlobalFifth.physical_terminal_nine_fifth_restrictions
