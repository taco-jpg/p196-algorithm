import P196.Direct196Nongrowth.TerminalTenOneTenSixth
open DecimalDigits FoldedDecimal NormalizationBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000

example
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 7 ≤ N)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hG5 : g 5 = 10) (hG6 : g 6 = 18) (hGL5 : carry g 5 = 0)
    (hE5 : nextColumns g N 5 = 2)
    (hEL5 : carry (nextColumns g N) 5 = 0)
    (hBL5 : carry (nextColumns (nextColumns g N) (N + 1)) 5 = 0)
    (hD5 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 5 ≤ 9) :
    False := by
  exact P196.Direct196Nongrowth.TerminalTenOneTenSixth.physical_ten_fifth_eighteen_sixth_impossible g N hg hN hcG hcE hcB hG5 hG6 hGL5 hE5 hEL5 hBL5 hD5

#print axioms P196.Direct196Nongrowth.TerminalTenOneTenSixth.physical_ten_fifth_eighteen_sixth_impossible
