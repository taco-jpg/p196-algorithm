import P196.RenewalSourceObstructions.SecondDivisors.SignedOuter
import P196.RenewalSourceObstructions.SourceRigidity.Canonical

/-! Two actual outer-pair removals exclude every width above the exceptional three-digit case. -/

namespace PaperX07SecondDivisors

open X07GuardBridge PaperX07Rigidity

private theorem pow_succ_int (n : Nat) :
    ((10 ^ (n + 1) : Nat) : Int) = 10 * (10 ^ n : Nat) := by
  rw [Nat.pow_succ, Int.natCast_mul]
  simp only [show ((10 : Nat) : Int) = (10 : Int) from rfl]
  ac_rfl

set_option maxHeartbeats 2000000 in
/-- The paper's nested mirror-difference obstruction, with genuine inner digit blocks. -/
theorem nested_difference_impossible (s u : Nat) (hs : 2 ≤ s)
    (hu : u < 10 ^ (s + 4))
    (he : 9 * difference (s + 4) u = 4 * (10 ^ (s + 4) : Nat) + 5) : False := by
  have hpow0 : 0 < 10 ^ (s + 4) := Nat.pow_pos (by omega)
  have hD0 : 0 < difference (s + 4) u := by omega
  have hM10 := ten_power_units (s + 4) (by omega)
  have hD10 : difference (s + 4) u % 10 = 5 := by omega
  obtain ⟨v, hv, hsplit, _, _⟩ := positive_difference_outer (s + 2) u 5
    (by simpa only [show s + 2 + 2 = s + 4 by omega] using hu)
    (by simpa only [show s + 2 + 2 = s + 4 by omega] using hD0)
    (by decide) (by decide)
    (by simpa only [show s + 2 + 2 = s + 4 by omega] using hD10)
  rw [show s + 2 + 2 = s + 4 by omega, show s + 2 + 1 = s + 3 by omega] at hsplit
  change difference (s + 4) u = 5 * ((10 ^ (s + 3) : Nat) - (1 : Int)) +
    10 * difference (s + 2) v at hsplit
  have hp4 : ((10 ^ (s + 4) : Nat) : Int) = 10 * (10 ^ (s + 3) : Nat) := by
    simpa only [show s + 3 + 1 = s + 4 by omega] using pow_succ_int (s + 3)
  have hp3 : ((10 ^ (s + 3) : Nat) : Int) = 10 * (10 ^ (s + 2) : Nat) := by
    simpa only [show s + 2 + 1 = s + 3 by omega] using pow_succ_int (s + 2)
  have hE : 9 * difference (s + 2) v = -5 * ((10 ^ (s + 2) : Nat) - (1 : Int)) := by
    simp only [Int.mul_sub, Int.mul_one] at hsplit ⊢
    omega
  let y := paddedReverse (s + 2) v
  have hy : y < 10 ^ (s + 2) := paddedReverse_lt (s + 2) v
  have hY : 9 * difference (s + 2) y = 5 * ((10 ^ (s + 2) : Nat) - (1 : Int)) := by
    dsimp [y]
    rw [difference_reverse (s + 2) v hv]
    omega
  have hM : 10 ≤ 10 ^ (s + 2) := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < 10) (show 1 ≤ s + 2 by omega)
  have hY0 : 0 < difference (s + 2) y := by omega
  have hM10' := ten_power_units (s + 2) (by omega)
  have hY10 : difference (s + 2) y % 10 = 5 := by omega
  obtain ⟨w, hw, hsplit2, _, _⟩ := positive_difference_outer s y 5 hy hY0
    (by decide) (by decide) hY10
  change difference (s + 2) y = 5 * ((10 ^ (s + 1) : Nat) - (1 : Int)) +
    10 * difference s w at hsplit2
  have hp2 : ((10 ^ (s + 2) : Nat) : Int) = 10 * (10 ^ (s + 1) : Nat) := by
    simpa only [show s + 1 + 1 = s + 2 by omega] using pow_succ_int (s + 1)
  have hp1 := pow_succ_int s
  have hW : 9 * difference s w = 5 * (10 ^ s : Nat) + 4 := by
    simp only [Int.mul_sub, Int.mul_one] at hsplit2 hY
    omega
  have hS0 : 0 < 10 ^ s := Nat.pow_pos (by omega)
  have hW0 : 0 < difference s w := by omega
  have hS10 := ten_power_units s (by omega)
  have hW10 : difference s w % 10 = 6 := by omega
  obtain ⟨t, ht, htSplit, _, htUpper⟩ := positive_difference_outer (s - 2) w 6
    (by simpa only [show s - 2 + 2 = s by omega] using hw)
    (by simpa only [show s - 2 + 2 = s by omega] using hW0)
    (by decide) (by decide)
    (by simpa only [show s - 2 + 2 = s by omega] using hW10)
  rw [show s - 2 + 2 = s by omega, show s - 2 + 1 = s - 1 by omega] at htUpper
  change difference s w < 5 * (10 ^ (s - 1) : Nat) at htUpper
  have hpS : ((10 ^ s : Nat) : Int) = 10 * (10 ^ (s - 1) : Nat) := by
    simpa only [show s - 1 + 1 = s by omega] using pow_succ_int (s - 1)
  omega

/-- The second-step scalar identity determines the exact inner mirror difference. -/
theorem inner_width_equation (h δ P C : Nat) (hh : 0 < h)
    (hδ5 : δ % 10 = 5)
    (hP : P + δ = 10 * paddedReverse h δ)
    (hC : C + P = 11 * 10 ^ h)
    (hC9 : 9 * C = 5 * (10 ^ (h + 1) - 1)) :
    9 * paddedReverse (h - 1) (δ / 10) = 9 * (δ / 10) + 4 * 10 ^ (h - 1) + 5 := by
  have hd := reverse_succ (h - 1) δ
  rw [show h - 1 + 1 = h by omega, hδ5] at hd
  have hsplit := Nat.mod_add_div δ 10
  rw [hδ5] at hsplit
  have hp := ten_power_split h 1 (by omega)
  simp only [Nat.pow_one] at hp
  have hp' : 10 ^ (h + 1) = 10 * 10 ^ h := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hp'] at hC9
  have hH : 0 < 10 ^ h := Nat.pow_pos (by omega)
  omega

/-- Every actual second-step factor satisfying the derived scale equations has width three. -/
theorem second_factor_width (h q : Nat) (e : CanonicalExit h q)
    (hz : e.z = 0) (hδ5 : e.δ % 10 = 5)
    (hC9 : 9 * e.C = 5 * (10 ^ (h + 1) - 1)) (hh9 : h % 9 = 3) : h = 3 := by
  by_cases hh3 : h = 3
  · exact hh3
  · have hh12 : 12 ≤ h := by omega
    have hCP := e.C_balance
    rw [hz, Nat.sub_zero] at hCP
    have hinner := inner_width_equation h e.δ e.P e.C (by omega) hδ5 e.P_balance hCP hC9
    have hδH := e.delta_bound
    rw [hz, Nat.sub_zero] at hδH
    have hy : e.δ / 10 < 10 ^ (h - 1) := by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 10)).mpr
      have hp := ten_power_split h 1 (by omega)
      rw [hp] at hδH
      simpa only [Nat.pow_one, Nat.mul_comm] using hδH
    have hinnerI : 9 * difference (h - 1) (e.δ / 10) = 4 * (10 ^ (h - 1) : Nat) + 5 := by
      unfold difference
      simp only [Int.mul_sub]
      omega
    exact False.elim (nested_difference_impossible (h - 5) (e.δ / 10) (by omega)
      (by simpa only [show h - 5 + 4 = h - 1 by omega] using hy)
      (by simpa only [show h - 5 + 4 = h - 1 by omega] using hinnerI))

end PaperX07SecondDivisors
