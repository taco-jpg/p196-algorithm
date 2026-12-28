import P196.Direct196Nongrowth.GrowingFiveNineFollowingCarry

open DecimalDigits FoldedDecimal OverflowCarryNormalization
set_option autoImplicit false

example (f : Nat → Nat) (L r : Nat)
    (hf : Admissible L f) (hRoom : 5 ≤ L)
    (hGrow : carry f L = 1)
    (hThree : f 3 = 5) (hFour : f 4 = 9)
    (hNext : nextColumns f L 4 = r + 7) :
    7 ≤ r ∧ r ≤ 8 ∧
    carry f 4 = 0 ∧ carry f 5 = 0 ∧
    carry f (L - 3) = 0 ∧
    carry f (L - 4) = r - 7 ∧
    carry f (L - 5) = r - 7 := by
  exact P196.Direct196Nongrowth.GrowingFiveNineFollowingCarry.growing_five_nine_following_carry f L r hf hRoom hGrow hThree hFour hNext

#print axioms P196.Direct196Nongrowth.GrowingFiveNineFollowingCarry.growing_five_nine_following_carry
