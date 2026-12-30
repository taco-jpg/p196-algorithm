import P196.CarryArithmetic.SpatialWeightsMod198.Necessity
import P196.CarryArithmetic.SpatialWeightsMod198.Sufficiency
import P196.CarryArithmetic.SpatialWeightsMod198.TestCount
import P196.CarryArithmetic.SpatialWeightsMod198.FiniteWeights

/-! Complete all-modulus classification of the source's768 spatial and
temporal weights on its2252 literal cyclic-carry tests. -/

namespace PaperSpatialWeightsMod198

open PaperBulkLinearCharges

theorem feasible_iff_divisor (M : Nat) : Feasible M ↔ M ∣ 198 :=
  ⟨feasible_modulus_divides198 M, feasible_of_divisor M⟩

/-- The paper normalizes the first weight as a residue class. Changing
only its integer representative to1 preserves every actual equation. -/
def ResidueFeasible (M : Nat) : Prop :=
  ∃ x : Nat → Int, Cong M (x 0) 1 ∧ ActualCovariance M x

theorem feasible_iff_residue_feasible (M : Nat) : Feasible M ↔ ResidueFeasible M := by
  constructor
  · rintro ⟨x, hx, h⟩
    refine ⟨x, ?_, h⟩
    rw [hx]
    exact Cong.refl _ _
  · rintro ⟨x, hx, h⟩
    let y : Nat → Int := fun i => if i = 0 then 1 else x i
    have hy : y 0 = 1 := rfl
    have he : ∀ i, Cong M (y i) (x i) := by
      intro i
      by_cases hi : i = 0
      · subst i
        exact hx.symm
      · simpa only [y, hi, if_false] using Cong.refl (M : Int) (x i)
    exact ⟨y, hy, covariance_of_weight_congruence M y x he h⟩

theorem residue_feasible_iff_divisor (M : Nat) : ResidueFeasible M ↔ M ∣ 198 :=
  (feasible_iff_residue_feasible M).symm.trans (feasible_iff_divisor M)

/-- Source statement, with its explicitM>=2 range and actual periodic
carry equations. No matrix-solution premise or search cap is supplied. -/
theorem all_moduli (M : Nat) (_hM : 2 ≤ M) : ResidueFeasible M ↔ M ∣ 198 :=
  residue_feasible_iff_divisor M

/-- Exact768-independent-coordinate formulation of the paper's theorem. -/
theorem all_moduli_finite768 (M : Nat) (_hM : 2 ≤ M) : FiniteFeasible M ↔ M ∣ 198 :=
  (finite_feasibility_iff M).trans (residue_feasible_iff_divisor M)

#print axioms actual_carry_semantics
#print axioms actual_input_carries_unique
#print axioms actual_output_carries_unique
#print axioms actual_covariance_iff
#print axioms actual_matrix_equations
#print axioms exact_test_count
#print axioms feasible_divides396
#print axioms feasible_not_multiple_four
#print axioms parity_actual_covariance
#print axioms standard_actual_covariance
#print axioms weights198_actual_covariance
#print axioms feasible_iff_divisor
#print axioms feasible_iff_residue_feasible
#print axioms all_moduli
#print axioms all_moduli_finite768

end PaperSpatialWeightsMod198
