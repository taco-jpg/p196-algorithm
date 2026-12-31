import P196.Dynamics.RepunitQuotients.Rigidity.Scalars

/-! The canonical leading block of the actual second exit iterate. -/

namespace PaperX07Rigidity

open X07GuardBridge Lychrel196

theorem exit_value_gt_square (H δ : Nat) (hH : 3 ≤ H) (hδ : 0 < δ) :
    H * H < (H - 1) * (H + 1 + δ) := by
  have hm := Nat.mul_le_mul_left (H - 1) (show H + 2 ≤ H + 1 + δ by omega)
  have he : (H - 1) * (H + 2) + (H + 2) = H * H + 2 * H := by
    calc
      _ = (H - 1 + 1) * (H + 2) := by rw [Nat.add_mul, Nat.one_mul]
      _ = H * (H + 2) := by rw [show H - 1 + 1 = H by omega]
      _ = _ := by rw [Nat.mul_add, Nat.mul_comm H 2]
  omega

/-- The signed second-step formula is converted back to an exact nonnegative balance. -/
theorem actual_second_balance (h δ z u P C : Nat)
    (hw : 2 * z + 2 ≤ h) (hδ0 : 0 < δ) (hδH : δ < 10 ^ h)
    (hu : 0 < u) (hu10 : u % 10 ≠ 0) (hδ : δ = 10 ^ z * u)
    (hP : P + δ = 10 * paddedReverse h δ)
    (hC : C + P = 11 * 10 ^ (h - z)) :
    step ((10 ^ h - 1) * (10 ^ h + 1 + δ)) + 10 ^ h * P + C =
      11 * 10 ^ h * 10 ^ h := by
  have hz := actual_second_step h δ z u hw hδ0 hδH hu hu10 hδ
  have hPI := congrArg (fun x : Nat => (x : Int)) hP
  have hCI := congrArg (fun x : Nat => (x : Int)) hC
  simp only [Int.natCast_add, Int.natCast_mul] at hPI hCI
  have hPI' : 10 * (paddedReverse h δ : Int) - (δ : Int) = (P : Int) := by omega
  rw [hPI'] at hz
  simp only [Int.sub_mul, Int.one_mul] at hz
  have he : ((step ((10 ^ h - 1) * (10 ^ h + 1 + δ)) + 10 ^ h * P + C : Nat) : Int) =
      ((11 * 10 ^ h * 10 ^ h : Nat) : Int) := by
    simp only [Int.natCast_add, Int.natCast_mul]
    change (step ((10 ^ h - 1) * (10 ^ h + 1 + δ)) : Int) +
      (10 ^ h : Nat) * (P : Int) + (C : Int) = 11 * (10 ^ h : Nat) * (10 ^ h : Nat)
    omega
  omega

theorem modulus_complement (H Z c : Nat) :
    (hH : 0 < H) →
    (hc0 : 0 < c) →
    (hcH : c < H) →
    (he : (Z + c) % H = 0) →
    (Z % H = H - c) := fun _hH hc0 hcH he => by
  have hs := Nat.mod_add_mod_eq (a := Z) (b := c) (c := H)
  rw [he, Nat.mod_eq_of_lt hcH, Nat.zero_add] at hs
  split at hs <;> omega

/-- Actual numerical bounds and the exact balance determine the canonical head and middle block. -/
theorem second_block_decomposition (H Z P C ell c : Nat)
    (hH : 0 < H) (hZlo : H * H < Z) (hZhi : Z < 11 * H * H)
    (hc0 : 0 < c) (hcH : c < H) (hC : C = ell * H + c)
    (hZ : Z + H * P + C = 11 * H * H) :
    ∃ a b, 1 ≤ a ∧ a ≤ 10 ∧ b < H ∧
      Z = a * H * H + b * H + (H - c) ∧
      a * H + b + P + ell + 1 = 11 * H := by
  have hmod := congrArg (fun x => x % H) hZ
  dsimp only at hmod
  rw [hC] at hmod
  simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.mul_zero,
    Nat.zero_mod, Nat.add_zero, Nat.zero_add, Nat.mod_eq_of_lt hcH, Nat.mod_mod] at hmod
  have hlow : Z % H = H - c := modulus_complement H Z c hH hc0 hcH (by
    simpa only [Nat.add_mod, Nat.mod_mod] using hmod)
  let a := Z / H / H
  let b := Z / H % H
  have hHH : 0 < H * H := Nat.mul_pos hH hH
  have haDiv : a = Z / (H * H) := Nat.div_div_eq_div_mul Z H H
  have ha0 : 1 ≤ a := by
    rw [haDiv]
    apply (Nat.le_div_iff_mul_le hHH).mpr
    simpa only [Nat.one_mul] using Nat.le_of_lt hZlo
  have ha10 : a ≤ 10 := by
    have hh : a < 11 := by
      rw [haDiv]
      apply (Nat.div_lt_iff_lt_mul hHH).mpr
      simpa only [Nat.mul_assoc] using hZhi
    omega
  have hbH : b < H := Nat.mod_lt _ hH
  have htop : b + H * a = Z / H := Nat.mod_add_div (Z / H) H
  have hZsplit : Z = a * H * H + b * H + (H - c) := by
    calc
      Z = Z % H + H * (Z / H) := (Nat.mod_add_div Z H).symm
      _ = (H - c) + H * (b + H * a) := by rw [hlow, htop]
      _ = _ := by simp only [Nat.mul_add]; ac_rfl
  have hprod : H * (a * H + b + P + ell + 1) = H * (11 * H) := by
    rw [hZsplit, hC] at hZ
    have hlowSum : H - c + c = H := by omega
    calc
      _ = (a * H * H + b * H + (H - c)) + H * P + (ell * H + c) := by
        calc
          _ = a * H * H + b * H + H * P + ell * H + H := by
            simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
            ac_rfl
          _ = a * H * H + b * H + H * P + ell * H + (H - c + c) := by
            rw [hlowSum]
          _ = _ := by ac_rfl
      _ = 11 * H * H := hZ
      _ = _ := by ac_rfl
  exact ⟨a, b, ha0, ha10, hbH, hZsplit, Nat.mul_left_cancel hH hprod⟩

end PaperX07Rigidity
