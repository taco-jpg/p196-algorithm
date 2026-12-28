import P196.Direct196Nongrowth.TenSmallReturnClockSafe

open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
open P196.Direct196Nongrowth.TenNinePairInterruption
open P196.Direct196Nongrowth.TenSmallReturnClockSafe

example
    (u : Nat → Nat) (L j z : Nat) (hu : Admissible L u)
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
    (hChoice : z = j + 1 ∨ (z = j + 2 ∧ u (j + 1) = 9))
    (hEight : u z = 8) :
    backCarry u L (z + 1) = 0 := by
  exact P196.Direct196Nongrowth.TenSmallReturnClockSafe.ten_small_return_eight_reflection_zero u L j z hu hRoom hcU hcV hcR hQGrow hTen hULow hUAfter hVLow hRLow hQLow hQPrevious hQPreviousBack hSeven hChoice hEight

#print axioms P196.Direct196Nongrowth.TenSmallReturnClockSafe.ten_small_return_eight_reflection_zero
