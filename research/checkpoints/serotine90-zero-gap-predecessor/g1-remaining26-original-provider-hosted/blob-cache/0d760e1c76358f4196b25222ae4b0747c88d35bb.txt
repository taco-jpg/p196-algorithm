import P196.Direct196Nongrowth.TerminalTenFourNineObstruction

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.TerminalTenFourNineObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000

example
    (h y z b d : Nat) (hh : h ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hB : b = 6 + 2 * h + y)
    (hD : d = (b + 1) % 10 + (b + z) % 10)
    (hLow : d ≤ 9) : h = 1 ∧ y = 1 := by
  exact ten_four_nine_terminal_seed h y z b d hh hy hz hB hD hLow

example
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 6 ≤ N)
    (hG2 : g 2 = 9) (hG3 : g 3 = 10) (hG4 : g 4 = 4) (hG5 : g 5 = 9)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hD5 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 5 ≤ 9) :
    False := by
  exact physical_ten_four_nine_terminal_impossible g N hg hN hG2 hG3 hG4 hG5 hcG hcE hcB hD5

#print axioms ten_four_nine_terminal_seed
#print axioms physical_ten_four_nine_terminal_impossible
