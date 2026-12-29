import P196.Direct196Nongrowth.TerminalTenFourteenSixthObstruction

open DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.TerminalTenFourteenSixthObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (e b d x y : Nat) (hx : x ≤ 1) (hy : y ≤ 1)
    (hE : e = 12 ∨ e = 13)
    (hB : b = e % 10 + (e + x) % 10)
    (hD : d = (b + 1) % 10 + (b + y) % 10)
    (hLow : d ≤ 9) :
    e = 12 ∧ x = 0 ∧ b = 4 ∧ y = 0 ∧ d = 9 := by
  exact twelve_thirteen_low_fifth_ports e b d x y hx hy hE hB hD hLow

example
    (e b d x y : Nat) (hLower : 6 ≤ e)
    (hEBack : 0 = (e + x) / 10)
    (hBBack : 0 = (b + y) / 10)
    (hB : b = (e + 1) % 10 + (e + x) % 10)
    (hD : d = b % 10 + (b + y) % 10) (hLow : d ≤ 9) : False := by
  exact low_one_zero_small_seventh_impossible e b d x y hLower hEBack hBBack hB hD hLow

example
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 7 ≤ N)
    (hG2 : g 2 = 9) (hG3 : g 3 = 10) (hG4 : g 4 = 14)
    (hG5 : g 5 = 16 ∨ g 5 = 17)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hD5 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 5 ≤ 9)
    (hD6 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 6 ≤ 9) :
    False := by
  exact physical_ten_fourteen_sixth_terminal_impossible
    g N hg hN hG2 hG3 hG4 hG5 hcG hcE hcB hD5 hD6

#print axioms twelve_thirteen_low_fifth_ports
#print axioms low_one_zero_small_seventh_impossible
#print axioms physical_ten_fourteen_sixth_terminal_impossible
