import P196.Direct196Nongrowth.TwoNongrowingHighExitBound

open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

example
    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u)
    (hi : i < L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hLow : carry u i = 1)
    (hBackSum : backCarry (nextColumns u L) L i +
      backCarry (nextColumns (nextColumns u L) L) L i ≤ 1) :
    u i ≤ 16 := by
  exact P196.Direct196Nongrowth.TwoNongrowingHighExitBound.two_nongrowing_low_one_small_back_sum u L i hu hi hcU hcV hLow hBackSum

#print axioms P196.Direct196Nongrowth.TwoNongrowingHighExitBound.two_nongrowing_low_one_small_back_sum
