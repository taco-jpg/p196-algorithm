import P196.Direct196Nongrowth.KFourOuterStepImage

/-!
Reuse the existing one-step image obstruction. An outer pair sum of five
in a genuine reverse-add output has only the correlated allocations
(units, leading) = (2,3) or (4,1). Consequently low allocation 1/0/0 is
already impossible from one incoming step, independently of the second
and third sums. No room, family equality or selected inverse is assumed.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourPositiveLowOneActual

open Lychrel196 DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false

/-- Exhaustive correlated outer allocations of an arbitrary canonical
step output with outer pair sum five. The zero input remains included. -/
theorem step_sum_five_outer_cases
    (n N W : Nat) (b : Nat → Nat)
    (hb : Canonical N b W) (hstep : step n = N)
    (hSum : columnSum b W 0 = 5) :
    (b 0 = 2 ∧ b (W - 1) = 3) ∨
    (b 0 = 4 ∧ b (W - 1) = 1) := by
  have hpos : 0 < b (W - 1) := hb.2.2.1
  have hsum : b 0 + b (W - 1) = 5 := by
    simpa only [columnSum, reflected, Nat.sub_zero] using hSum
  by_cases hone : b (W - 1) = 1
  · exact Or.inr ⟨by omega, hone⟩
  · have hgt : 1 < b (W - 1) := by omega
    by_cases hsame : b (W - 1) = b 0
    · omega
    · by_cases hnext : b (W - 1) = b 0 + 1
      · exact Or.inl ⟨by omega, by omega⟩
      · exact False.elim
          (KFourOuterStepImage.leading_units_image_obstruction
            N W b hb hgt ⟨hsame, hnext⟩ n hstep)

/-- The requested low1/0/0 exclusion needs only its units digit and
outer sum. Every positive canonical width and arbitrary input is covered. -/
theorem sum_five_low_one_not_in_image
    (N W n : Nat) (b : Nat → Nat)
    (hb : Canonical N b W) (hSum : columnSum b W 0 = 5)
    (hLow : b 0 = 1) : step n ≠ N := by
  intro hstep
  rcases step_sum_five_outer_cases n N W b hb hstep hSum with h | h
  · omega
  · omega

/-- A three-step preimage is excluded through its last edge. No canonical
selector or width restriction for the three input rows is needed. -/
theorem sum_five_low_one_not_in_three_step_image
    (N W Z : Nat) (b : Nat → Nat)
    (hb : Canonical N b W) (hSum : columnSum b W 0 = 5)
    (hLow : b 0 = 1) : step (step (step Z)) ≠ N := by
  exact sum_five_low_one_not_in_image N W (step (step Z)) b hb hSum hLow

/-- The actual clock supplies the incoming edge. This does not assert a
digit allocation or that the sum-five arm occurs in the original orbit. -/
theorem actual_clock_sum_five_outer_cases
    (k W : Nat) (b : Nat → Nat) (hk : 0 < k)
    (hb : Canonical (orbit 196 k) b W)
    (hSum : columnSum b W 0 = 5) :
    (b 0 = 2 ∧ b (W - 1) = 3) ∨
    (b 0 = 4 ∧ b (W - 1) = 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact step_sum_five_outer_cases (orbit 196 j) (orbit 196 (j + 1)) W b
    hb rfl hSum

#print axioms step_sum_five_outer_cases
#print axioms sum_five_low_one_not_in_image
#print axioms sum_five_low_one_not_in_three_step_image
#print axioms actual_clock_sum_five_outer_cases

end Direct196Nongrowth.KFourPositiveLowOneActual
