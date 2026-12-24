import P196.Periodic.AffineReturns.AffineRuns.Sums

/-! Integer representatives of modular charges. All arguments are
algebraic congruences, with no field or prime-modulus assumption. -/

namespace PaperBulkLinearCharges

open MovingCorridorFlux PaperAffineRuns

def Cong (M x y : Int) : Prop := M ∣ x - y

theorem cong_iff_emod (M x y : Int) : Cong M x y ↔ x % M = y % M := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  exact Int.dvd_iff_emod_eq_zero

namespace Cong

theorem refl (M x : Int) : Cong M x x := by
  unfold Cong
  simpa using Int.dvd_zero M

theorem symm {M x y : Int} (h : Cong M x y) : Cong M y x := by
  apply (cong_iff_emod M y x).mpr
  exact ((cong_iff_emod M x y).mp h).symm

theorem trans {M x y z : Int} (hxy : Cong M x y) (hyz : Cong M y z) : Cong M x z := by
  apply (cong_iff_emod M x z).mpr
  exact ((cong_iff_emod M x y).mp hxy).trans ((cong_iff_emod M y z).mp hyz)

theorem add {M x y z w : Int} (hxy : Cong M x y) (hzw : Cong M z w) :
    Cong M (x + z) (y + w) := by
  have hh := Int.dvd_add hxy hzw
  have he : (x - y) + (z - w) = (x + z) - (y + w) := by omega
  rwa [he] at hh

theorem sub {M x y z w : Int} (hxy : Cong M x y) (hzw : Cong M z w) :
    Cong M (x - z) (y - w) := by
  have hh := Int.dvd_sub hxy hzw
  have he : (x - y) - (z - w) = (x - z) - (y - w) := by omega
  rwa [he] at hh

theorem mul_left {M x y : Int} (h : Cong M x y) (c : Int) : Cong M (c * x) (c * y) := by
  have hh := Int.dvd_trans h (Int.dvd_mul_left c (x - y))
  rwa [Int.mul_sub] at hh

theorem mul_right {M x y : Int} (h : Cong M x y) (c : Int) : Cong M (x * c) (y * c) := by
  simpa only [Int.mul_comm] using h.mul_left c

theorem pow {M x y : Int} (h : Cong M x y) (n : Nat) : Cong M (x ^ n) (y ^ n) := by
  induction n with
  | zero => exact refl _ _
  | succ n ih =>
    simpa only [Int.pow_succ] using (ih.mul_right x).trans (h.mul_left (y ^ n))

theorem zero_iff {M x y : Int} (h : Cong M x y) : Cong M x 0 ↔ Cong M y 0 :=
  ⟨fun hh => h.symm.trans hh, fun hh => h.trans hh⟩

theorem sum {M : Int} (n : Nat) (f g : Nat → Int)
    (h : ∀ i, i < n → Cong M (f i) (g i)) :
    Cong M (prefixSum f n) (prefixSum g n) := by
  induction n with
  | zero => exact refl _ _
  | succ n ih =>
    exact (ih (fun i hi => h i (by omega))).add (h n (by omega))

theorem eq_of_bounds {M x y : Int} (h : Cong M x y)
    (hx : 0 ≤ x ∧ x < M) (hy : 0 ≤ y ∧ y < M) : x = y := by
  have hh := (cong_iff_emod M x y).mp h
  rwa [Int.emod_eq_of_lt hx.1 hx.2, Int.emod_eq_of_lt hy.1 hy.2] at hh

end Cong

theorem cong_mod (M x : Int) : Cong M (x % M) x := by
  apply (cong_iff_emod M _ _).mpr
  exact Int.emod_emod x M

theorem cong_zero_iff (M x : Int) : Cong M x 0 ↔ M ∣ x := by simp [Cong]

end PaperBulkLinearCharges
