import P196.Direct196Nongrowth.TenNinePairInterruption

open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
open P196.Direct196Nongrowth.TenNinePairInterruption

example
    (u : Nat → Nat) (L j : Nat) (hu : Admissible L u)
    (hRoom : 0 < j ∧ j + 2 < L)
    (hcU : carry u L = 0) (hcV : carry (V u L) L = 0)
    (hcR : carry (R u L) L = 0) (hQGrow : carry (Q u L) L = 1)
    (hTen : u j = 10) (hULow : carry u j = 1)
    (hUAfter : backCarry u L (j + 1) = 0)
    (hVLow : carry (V u L) j = 0) (hRLow : carry (R u L) j = 0)
    (hQLow : carry (Q u L) j = 0)
    (hQPrevious : Q u L (j - 1) =
      2 * backCarry (V u L) L j + backCarry (R u L) L j)
    (hQPreviousBack : backCarry (Q u L) L (j - 1) = 0)
    (hSeven : E u L j = 7 → backCarry (E u L) (L + 1) (j + 1) = 0)
    (hNotThirteen : E u L (j + 1) ≠ 13)
    (hNotEighteen : E u L (j + 2) ≠ 18)
    (hNextNine : u (j + 1) = 9) (hAfterNine : u (j + 2) = 9) : False := by
  exact P196.Direct196Nongrowth.TenNinePairInterruption.ten_two_nines_impossible u L j hu hRoom hcU hcV hcR hQGrow hTen hULow hUAfter hVLow hRLow hQLow hQPrevious hQPreviousBack hSeven hNotThirteen hNotEighteen hNextNine hAfterNine

#print axioms P196.Direct196Nongrowth.TenNinePairInterruption.ten_two_nines_impossible

example
    (u : Nat → Nat) (L j : Nat) (hu : Admissible L u)
    (hRoom : 0 < j ∧ j + 2 < L)
    (hcU : carry u L = 0) (hcV : carry (V u L) L = 0)
    (hcR : carry (R u L) L = 0) (hQGrow : carry (Q u L) L = 1)
    (hTen : u j = 10) (hULow : carry u j = 1)
    (hUAfter : backCarry u L (j + 1) = 0)
    (hVLow : carry (V u L) j = 0) (hRLow : carry (R u L) j = 0)
    (hQLow : carry (Q u L) j = 0)
    (hQPrevious : Q u L (j - 1) =
      2 * backCarry (V u L) L j + backCarry (R u L) L j)
    (hQPreviousBack : backCarry (Q u L) L (j - 1) = 0)
    (hSeven : E u L j = 7 → backCarry (E u L) (L + 1) (j + 1) = 0)
    (hNotThirteen : E u L (j + 1) ≠ 13)
    (hNotEighteen : E u L (j + 2) ≠ 18) :
    SmallReturn u L j := by
  exact P196.Direct196Nongrowth.TenNinePairInterruption.ten_first_exit_small_return u L j hu hRoom hcU hcV hcR hQGrow hTen hULow hUAfter hVLow hRLow hQLow hQPrevious hQPreviousBack hSeven hNotThirteen hNotEighteen

#print axioms P196.Direct196Nongrowth.TenNinePairInterruption.ten_first_exit_small_return
