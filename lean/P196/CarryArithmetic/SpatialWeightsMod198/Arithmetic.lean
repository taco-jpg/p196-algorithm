import P196.CarryArithmetic.SpatialWeightsMod198.CertificateData

/-! The unbounded modulus deduction. The only small finite arithmetic
here concerns divisors of4, after an arbitrary modulus has been proved
to divide396 by the actual source equations. -/

namespace PaperSpatialWeightsMod198

theorem certificate_rhs_gcd :
    Nat.gcd (Nat.gcd rhs0.natAbs rhs1.natAbs) (Nat.gcd rhs2.natAbs rhs3.natAbs) = 396 := by
  decide +kernel

theorem four_constants_force396 (M : Nat)
    (h0 : (M : Int) ∣ -rhs0) (h1 : (M : Int) ∣ -rhs1)
    (h2 : (M : Int) ∣ -rhs2) (h3 : (M : Int) ∣ -rhs3) : M ∣ 396 := by
  have h0' : M ∣ rhs0.natAbs := by
    simpa only [Int.natAbs_neg] using Int.ofNat_dvd_left.mp h0
  have h1' : M ∣ rhs1.natAbs := by
    simpa only [Int.natAbs_neg] using Int.ofNat_dvd_left.mp h1
  have h2' : M ∣ rhs2.natAbs := by
    simpa only [Int.natAbs_neg] using Int.ofNat_dvd_left.mp h2
  have h3' : M ∣ rhs3.natAbs := by
    simpa only [Int.natAbs_neg] using Int.ofNat_dvd_left.mp h3
  have hh := Nat.dvd_gcd (Nat.dvd_gcd h0' h1') (Nat.dvd_gcd h2' h3')
  rwa [certificate_rhs_gcd] at hh

theorem divisor396_without_four (M : Nat) (hM : M ∣ 396) (h4 : ¬4 ∣ M) : M ∣ 198 := by
  have hg := Nat.gcd_dvd_right M 4
  have hgM := Nat.gcd_dvd_left M 4
  have hg_le : Nat.gcd M 4 ≤ 4 := Nat.le_of_dvd (by decide) hg
  have hg_ne : Nat.gcd M 4 ≠ 4 := by
    intro h
    rw [h] at hgM
    exact h4 hgM
  have hsmall : ∀ k, k < 5 → k ∣ 4 → k ≠ 4 → k ∣ 2 := by decide +kernel
  have hg2 := hsmall (Nat.gcd M 4) (by omega) hg hg_ne
  have hres : M ∣ Nat.gcd M 4 * 99 :=
    Nat.dvd_gcd_mul_iff_dvd_mul.mpr hM
  exact Nat.dvd_trans hres (Nat.mul_dvd_mul_right hg2 99)

end PaperSpatialWeightsMod198
