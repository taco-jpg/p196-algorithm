import P196.Direct196Nongrowth.TerminalTenSixHighObstruction

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.TerminalTenSixHighObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (y low z b d : Nat) (hy : y ≤ 1) (hlow : low ≤ 1) (hz : z ≤ 1)
    (hB : b = 14 + y)
    (hD : d = (b + low) % 10 + (b + z) % 10)
    (hLow : d ≤ 9) : y = 0 := by
  exact ten_six_terminal_low_reverse_zero y low z b d hy hlow hz hB hD hLow

example
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 6 ≤ N)
    (hG2 : g 2 = 9) (hG3 : g 3 = 10) (hG4 : g 4 = 6)
    (hG5 : g 5 = 16 ∨ g 5 = 17)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hD4 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 4 ≤ 9) :
    False := by
  exact physical_ten_six_high_terminal_impossible g N hg hN hG2 hG3 hG4 hG5 hcG hcE hcB hD4

#print axioms ten_six_terminal_low_reverse_zero
#print axioms physical_ten_six_high_terminal_impossible
