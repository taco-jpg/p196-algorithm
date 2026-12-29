import P196.Direct196Nongrowth.KFourPositiveLowOneActual

open Lychrel196 DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false

example
    (n N W : Nat) (b : Nat → Nat)
    (hb : Canonical N b W) (hstep : step n = N)
    (hSum : columnSum b W 0 = 5) :
    (b 0 = 2 ∧ b (W - 1) = 3) ∨
    (b 0 = 4 ∧ b (W - 1) = 1) := by
  exact @Direct196Nongrowth.KFourPositiveLowOneActual.step_sum_five_outer_cases n N W b hb hstep hSum

#print axioms Direct196Nongrowth.KFourPositiveLowOneActual.step_sum_five_outer_cases

example
    (N W n : Nat) (b : Nat → Nat)
    (hb : Canonical N b W) (hSum : columnSum b W 0 = 5)
    (hLow : b 0 = 1) : step n ≠ N := by
  exact @Direct196Nongrowth.KFourPositiveLowOneActual.sum_five_low_one_not_in_image N W n b hb hSum hLow

#print axioms Direct196Nongrowth.KFourPositiveLowOneActual.sum_five_low_one_not_in_image

example
    (N W Z : Nat) (b : Nat → Nat)
    (hb : Canonical N b W) (hSum : columnSum b W 0 = 5)
    (hLow : b 0 = 1) : step (step (step Z)) ≠ N := by
  exact @Direct196Nongrowth.KFourPositiveLowOneActual.sum_five_low_one_not_in_three_step_image N W Z b hb hSum hLow

#print axioms Direct196Nongrowth.KFourPositiveLowOneActual.sum_five_low_one_not_in_three_step_image

example
    (k W : Nat) (b : Nat → Nat) (hk : 0 < k)
    (hb : Canonical (orbit 196 k) b W)
    (hSum : columnSum b W 0 = 5) :
    (b 0 = 2 ∧ b (W - 1) = 3) ∨
    (b 0 = 4 ∧ b (W - 1) = 1) := by
  exact @Direct196Nongrowth.KFourPositiveLowOneActual.actual_clock_sum_five_outer_cases k W b hk hb hSum

#print axioms Direct196Nongrowth.KFourPositiveLowOneActual.actual_clock_sum_five_outer_cases

