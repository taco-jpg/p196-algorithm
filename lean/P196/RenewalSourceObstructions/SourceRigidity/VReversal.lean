import P196.RenewalSourceObstructions.SourceRigidity.UReversal

/-! Actual padded words for the second trailing-zero scale, after the head is forced to five. -/

namespace PaperX07Rigidity

open X07GuardBridge

theorem reverse_single_digit (n a : Nat) (hn : 0 < n) (ha : a < 10) :
    paddedReverse n a = a * 10 ^ (n - 1) := by
  have hr := reverse_high_zeros 1 (n - 1) a (by simpa using ha)
  simpa only [show 1 + (n - 1) = n by omega, reverse_one,
    Nat.mod_eq_of_lt ha, Nat.mul_comm] using hr

theorem V_reversal_blocks (h v x c b : Nat) (hv0 : 0 < v) (hvh : v < h)
    (hx0 : 0 < x) (hx10 : x % 10 ≠ 0) (hx : x < 10 ^ (h - v))
    (hc : c = 10 ^ v * x + 5) (hb : b + 6 = c) :
    10 * paddedReverse h b + 11 * 10 ^ (h - v) =
        10 * paddedReverse (h - v) x + 10 * 10 ^ h ∧
      10 * paddedReverse h (c - 1) =
        4 * 10 ^ h + 10 * paddedReverse (h - v) x := by
  have hU : 0 < 10 ^ v := Nat.pow_pos (by omega)
  have hxprod : 0 < 10 ^ v * x := Nat.mul_pos hU hx0
  have hb' : b = 10 ^ v * x - 1 := by omega
  have hr := reverse_predecessor_zeros v (h - v - 1) x hx0
    (by simpa only [show h - v - 1 + 1 = h - v by omega] using hx) hx10
  rw [show v + (h - v - 1 + 1) = h by omega, ← hb'] at hr
  have hz := reverse_low_zeros v (h - v) x hx
  rw [show v + (h - v) = h by omega] at hz
  rw [hz] at hr
  have hK : 10 ^ (h - v) = 10 * 10 ^ (h - v - 1) := by
    have hp := Nat.pow_succ 10 (h - v - 1)
    simpa only [Nat.succ_eq_add_one, show h - v - 1 + 1 = h - v by omega,
      Nat.mul_comm] using hp
  have h4 : 4 < 10 ^ v := by
    have hp := Nat.pow_le_pow_right (by omega : 0 < 10) (show 1 ≤ v by omega)
    change 10 ≤ 10 ^ v at hp
    omega
  have hc' : c - 1 = 4 + 10 ^ v * x := by omega
  have hcRev := reverse_blocks v (h - v) 4 x h4 hx
  rw [show v + (h - v) = h by omega, ← hc', reverse_single_digit v 4 hv0 (by decide)] at hcRev
  have hprod : 10 ^ (h - v) * (4 * 10 ^ (v - 1)) = 4 * 10 ^ (h - 1) := by
    calc
      _ = 4 * (10 ^ (h - v) * 10 ^ (v - 1)) := by ac_rfl
      _ = _ := by rw [← Nat.pow_add, show h - v + (v - 1) = h - 1 by omega]
  rw [hprod] at hcRev
  have hH : 10 ^ h = 10 * 10 ^ (h - 1) := by
    have hp := Nat.pow_succ 10 (h - 1)
    simpa only [Nat.succ_eq_add_one, show h - 1 + 1 = h by omega, Nat.mul_comm] using hp
  constructor <;> omega

/-- The central block has the exact signed mirror-difference formula of Section 5. -/
theorem V_inner_difference (h δ d P c : Nat) (hh : 0 < h)
    (hδ : δ % 10 = 5) (hd : d = paddedReverse h δ)
    (hP : P + δ = 10 * d) (hc : 5 * 10 ^ h + c + P = 11 * 10 ^ h) :
    c - 5 + 10 * paddedReverse (h - 1) (δ / 10) =
      10 ^ h + 10 * (δ / 10) := by
  have hr := reverse_succ (h - 1) δ
  rw [show h - 1 + 1 = h by omega, hδ, ← hd] at hr
  have hdiv := Nat.mod_add_div δ 10
  rw [hδ] at hdiv
  have hpow : 10 ^ h = 10 * 10 ^ (h - 1) := by
    have hp := Nat.pow_succ 10 (h - 1)
    simpa only [Nat.succ_eq_add_one, show h - 1 + 1 = h by omega, Nat.mul_comm] using hp
  omega

/-- A second zero beyond the units place forces matching outer digits of the inner word. -/
theorem V_large_word_lower (h v x y : Nat) (hh : 2 ≤ h) (hv : 2 ≤ v)
    (hy : y < 10 ^ (h - 1))
    (he : 10 ^ v * x + 10 * paddedReverse (h - 1) y = 10 ^ h + 10 * y) :
    9 * 10 ^ h < 10 * (10 ^ v * x) := by
  have hpowH := ten_power_split h 2 hh
  have hpowV := ten_power_split v 2 hv
  have hH100 : 10 ^ h % 100 = 0 := by rw [hpowH]; exact Nat.mul_mod_right 100 _
  have hV100 : (10 ^ v * x) % 100 = 0 := by
    rw [hpowV, Nat.mul_assoc]
    exact Nat.mul_mod_right 100 _
  have hmatch : y % 10 = paddedReverse (h - 1) y % 10 := by omega
  have hrevBound := paddedReverse_lt (h - 1) y
  have hb := reverse_congr_bound 1 (h - 2) y (paddedReverse (h - 1) y)
    (by simpa only [show 1 + (h - 2) = h - 1 by omega] using hy)
    (by simpa only [show 1 + (h - 2) = h - 1 by omega] using hrevBound)
    (by simpa using hmatch)
  rw [show 1 + (h - 2) = h - 1 by omega, reverse_involution (h - 1) y hy] at hb
  have hH : 10 ^ h = 100 * 10 ^ (h - 2) := by simpa using hpowH
  omega

end PaperX07Rigidity
