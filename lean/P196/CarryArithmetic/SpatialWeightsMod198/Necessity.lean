import P196.CarryArithmetic.SpatialWeightsMod198.Verified
import P196.CarryArithmetic.SpatialWeightsMod198.Arithmetic
import P196.CarryArithmetic.SpatialWeightsMod198.Certificate0
import P196.CarryArithmetic.SpatialWeightsMod198.Certificate1
import P196.CarryArithmetic.SpatialWeightsMod198.Certificate2
import P196.CarryArithmetic.SpatialWeightsMod198.Certificate3
import P196.CarryArithmetic.SpatialWeightsMod198.Torsion

/-! Every normalized actual-carry solution obeys all five checked
certificates. Their consequences hold for arbitrary moduli, with no cap. -/

namespace PaperSpatialWeightsMod198

open PaperBulkLinearCharges

theorem integerCertificate0_constraint (M : Int) (x : Nat → Int)
    (hsource : ∀ tag, validTag tag = true → Cong M (evaluate (equationTerms tag) x) 0) :
    M ∣ -rhs0 * x 0 :=
  normalized_certificate_dvd 0 M integerCertificate0 equationTerms x 0 (-rhs0)
    (Int.dvd_zero M) integerCertificate0_checked
    (checked_block_rows M x integerCertificate0 integerCertificate0_tags hsource)

theorem integerCertificate1_constraint (M : Int) (x : Nat → Int)
    (hsource : ∀ tag, validTag tag = true → Cong M (evaluate (equationTerms tag) x) 0) :
    M ∣ -rhs1 * x 0 :=
  normalized_certificate_dvd 0 M integerCertificate1 equationTerms x 0 (-rhs1)
    (Int.dvd_zero M) integerCertificate1_checked
    (checked_block_rows M x integerCertificate1 integerCertificate1_tags hsource)

theorem feasible_divides396 (M : Nat) (h : Feasible M) : M ∣ 396 := by
  obtain ⟨x, hx, ha⟩ := h
  have hs := actual_matrix_equations M x ha
  apply four_constants_force396 M
  · simpa only [hx, Int.mul_one] using integerCertificate0_constraint M x hs
  · simpa only [hx, Int.mul_one] using integerCertificate1_constraint M x hs
  · simpa only [hx, Int.mul_one] using integerCertificate2_constraint M x hs
  · simpa only [hx, Int.mul_one] using integerCertificate3_constraint M x hs

theorem feasible_not_multiple_four (M : Nat) (h : Feasible M) : ¬4 ∣ M := by
  obtain ⟨x, hx, ha⟩ := h
  have hs := actual_matrix_equations M x ha
  intro h4
  have h4' : (4 : Int) ∣ (M : Int) := Int.ofNat_dvd.mpr h4
  have hh := normalized_certificate_mod4 M torsionCertificate equationTerms x 0 2 h4'
    torsionCertificate_checked (checked_block_rows M x torsionCertificate torsionCertificate_tags hs)
  rw [hx, Int.mul_one] at hh
  exact (by decide : ¬(4 : Int) ∣ 2) hh

theorem feasible_modulus_divides198 (M : Nat) (h : Feasible M) : M ∣ 198 :=
  divisor396_without_four M (feasible_divides396 M h) (feasible_not_multiple_four M h)

end PaperSpatialWeightsMod198
