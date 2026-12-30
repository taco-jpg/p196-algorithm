import P196.Direct196Nongrowth.TerminalTenFifteenEighteenObstruction

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.TerminalTenFifteenEighteenObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 6 ≤ N)
    (hG2 : g 2 = 9) (hG3 : g 3 = 10) (hG4 : g 4 = 15)
    (hG5 : g 5 = 18)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hD4 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 4 ≤ 9) :
    False := by
  exact physical_ten_fifteen_eighteen_terminal_impossible g N hg hN hG2 hG3 hG4 hG5 hcG hcE hcB hD4

#print axioms P196.Direct196Nongrowth.TerminalTenFifteenEighteenObstruction.physical_ten_fifteen_eighteen_terminal_impossible
