import P196.Direct196Nongrowth.Earlier000HighFourteenFifthObstruction
open DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.Earlier000HighFourteenFifthObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 200000

example
    (a b c x y z : Nat)
    (hA : 0 = (a + x) / 10)
    (hB : 0 = (b + y) / 10)
    (hC : 0 = (c + z) / 10)
    (hAB : b + 10 * ((a + 1) / 10) = 2 * a + 1 + x)
    (hBC : c + 10 * (b / 10) = 2 * b + y) :
    a ≤ 1 ∧ b ≤ 4 := by
  exact reverse_zero_fifth_small a b c x y z hA hB hC hAB hBC

example
    (q : Nat → Nat) (K : Nat) (hq : Admissible K q)
    (hK : 5 ≤ K) (hGrow : carry q K = 1) (hThird : q 3 = 4) :
    4 ≤ nextColumns q K 4 := by
  exact growing_fourth_lower_of_third_four q K hq hK hGrow hThird

#print axioms reverse_zero_fifth_small
#print axioms growing_fourth_lower_of_third_four
