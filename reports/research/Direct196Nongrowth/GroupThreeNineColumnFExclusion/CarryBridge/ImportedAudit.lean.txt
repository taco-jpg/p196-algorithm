import P196.Direct196Nongrowth.GroupThreeShortCarryBridge

set_option autoImplicit false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

example
    (f : Nat → Nat) (L : Nat) (hf : Admissible L f) (hRoom : 7 ≤ L)
    (hOuter : f 0 = 18) (hSix : f 6 = 9)
    (hLow : carry f 7 = 0) (hBack : backCarry f L 6 = 1) :
    backCarry (nextColumns f L) (L + 1) 7 = 0 := by
  exact P196.Direct196Nongrowth.GroupThreeShortCarryBridge.growing_nine_zero_low_forces_next_back_zero f L hf hRoom hOuter hSix hLow hBack

#print axioms P196.Direct196Nongrowth.GroupThreeShortCarryBridge.growing_nine_zero_low_forces_next_back_zero
