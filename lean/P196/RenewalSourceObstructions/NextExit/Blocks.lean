import P196.RenewalSourceObstructions.SourceRigidity.Padded

/-! Literal padded blocks for the next exit after a shortest X07 return. -/

namespace PaperX07NextExit

open X07GuardBridge PaperX07Rigidity DecimalQuantitativeMass

def scale (n : Nat) : Nat := 10 ^ (n + 2)

def initial (n : Nat) : Nat := 11 * scale n

def param (n t : Nat) : Nat := 11 * t * (scale n - 1) + 110

def complement (n t : Nat) : Nat :=
  (11 * t - 10) + 100 * ((10 ^ n - 1) + 10 ^ n * (11 * (9 - t)))

theorem scale_ge (n : Nat) : 100 ≤ scale n := by
  unfold scale
  exact Nat.pow_le_pow_right (by decide : 0 < 10) (show 2 ≤ n + 2 by omega)

theorem scale_split (n : Nat) : scale n = 100 * 10 ^ n := by
  simp [scale, Nat.pow_add, Nat.mul_comm]

theorem threshold (n : Nat) : 10 ^ (n + 4) = 100 * scale n := by
  rw [show n + 4 = (n + 2) + 2 by omega, Nat.pow_add]
  simp [scale, Nat.mul_comm]

theorem param_balance (n t : Nat) :
    param n t + 11 * t = 11 * t * scale n + 110 := by
  have hs := scale_ge n
  have hb := congrArg (fun x => 11 * t * x)
    (Nat.sub_add_cancel (show 1 ≤ scale n by omega))
  simp only [Nat.mul_add, Nat.mul_one] at hb
  unfold param
  omega

theorem repeated_pair_reverse (a : Nat) (ha : a < 10) :
    paddedReverse 2 (11 * a) = 11 * a := by
  have hq : 11 * a / 10 = a := by omega
  have hr : 11 * a % 10 = a := by omega
  rw [show 2 = 1 + 1 by rfl, reverse_succ, reverse_one, hq, hr]
  simp only [Nat.pow_one]
  omega

theorem lower_pair_reverse (t : Nat) (ht : 1 ≤ t) (hu : t ≤ 8) :
    paddedReverse 2 (11 * t - 10) = 11 * t - 1 := by
  have hq : (11 * t - 10) / 10 = t - 1 := by omega
  have hr : (11 * t - 10) % 10 = t := by omega
  have hh : (t - 1) % 10 = t - 1 := Nat.mod_eq_of_lt (by omega)
  rw [show 2 = 1 + 1 by rfl, reverse_succ, reverse_one, hq, hr, hh]
  simp only [Nat.pow_one]
  omega

/-- The block is literally `(9-t)(9-t)`, then `n` nines, then `(t-1)t`. -/
theorem complement_balance (n t : Nat) (ht : 1 ≤ t) (hu : t ≤ 8) :
    complement n t + param n t = 10 ^ (n + 4) := by
  have hR : 0 < 10 ^ n := Nat.pow_pos (by decide)
  have hlo : 11 * t - 10 + 10 = 11 * t := by omega
  have hhi : 11 * (9 - t) + 11 * t = 99 := by omega
  have hm := congrArg (fun x => scale n * x) hhi
  simp only [Nat.mul_add] at hm
  have hn := congrArg (fun x => 100 * x)
    (Nat.sub_add_cancel (show 1 ≤ 10 ^ n by omega))
  simp only [Nat.mul_add, Nat.mul_one] at hn
  have hp := param_balance n t
  have hc : complement n t =
      (11 * t - 10) + 100 * (10 ^ n - 1) + scale n * (11 * (9 - t)) := by
    simp only [complement, Nat.mul_add, scale_split]
    ac_rfl
  rw [hc, threshold]
  rw [← scale_split] at hn
  have hc1 : scale n * (11 * t) = 11 * t * scale n := by ac_rfl
  rw [hc1] at hm
  omega

/-- Reversal is proved from the three literal digit blocks, uniformly in their width. -/
theorem complement_reverse (n t : Nat) (ht : 1 ≤ t) (hu : t ≤ 8) :
    paddedReverse (n + 4) (complement n t) =
      11 * (9 - t) + 100 * (10 ^ n - 1) + scale n * (11 * t - 1) := by
  have hR : 0 < 10 ^ n := Nat.pow_pos (by decide)
  have hlo : 11 * t - 10 < 10 ^ 2 := by omega
  have hhi : 11 * (9 - t) < 10 ^ 2 := by omega
  have hin : (10 ^ n - 1) + 10 ^ n * (11 * (9 - t)) < 10 ^ (n + 2) := by
    have hm := Nat.mul_le_mul_left (10 ^ n) (show 11 * (9 - t) ≤ 99 by omega)
    rw [Nat.pow_add]
    simp only [show 10 ^ 2 = 100 by decide]
    omega
  have houter := reverse_blocks 2 (n + 2) (11 * t - 10)
    ((10 ^ n - 1) + 10 ^ n * (11 * (9 - t))) hlo hin
  have hinner := reverse_blocks n 2 (10 ^ n - 1) (11 * (9 - t)) (by omega) hhi
  rw [reverse_nines, repeated_pair_reverse (9 - t) (by omega)] at hinner
  rw [lower_pair_reverse t ht hu, hinner] at houter
  simpa only [show 2 + (n + 2) = n + 4 by omega, complement, scale,
    show 10 ^ 2 = 100 by decide] using houter

theorem complement_reverse_balance (n t : Nat) (ht : 1 ≤ t) (hu : t ≤ 8) :
    paddedReverse (n + 4) (10 ^ (n + 4) - param n t) + 1 =
      11 * t * (scale n - 1) := by
  have hb := complement_balance n t ht hu
  have hc : 10 ^ (n + 4) - param n t = complement n t := by omega
  rw [hc, complement_reverse n t ht hu]
  have hs := scale_ge n
  have hR : 0 < 10 ^ n := Nat.pow_pos (by decide)
  have hn := congrArg (fun x => 100 * x)
    (Nat.sub_add_cancel (show 1 ≤ 10 ^ n by omega))
  simp only [Nat.mul_add, Nat.mul_one] at hn
  rw [← scale_split] at hn
  have hhi : 11 * (9 - t) + 11 * t = 99 := by omega
  have hm := congrArg (fun x => scale n * x)
    (show 11 * t - 1 + 1 = 11 * t by omega)
  simp only [Nat.mul_add, Nat.mul_one] at hm
  have hp := param_balance n t
  unfold param at hp
  have hm1 : scale n * (11 * t) = 11 * t * scale n := by ac_rfl
  rw [hm1] at hm
  omega

theorem full_decimal_length (m q : Nat) (hm : 0 < m)
    (hlo : 10 ^ (m - 1) < q) (hhi : q < 10 ^ m) : decimalLength q = m := by
  have hp : 0 < 10 ^ (m - 1) := Nat.pow_pos (by decide)
  obtain ⟨hd, hl, hh⟩ := decimalLength_bounds q (by omega)
  have ha : decimalLength q ≤ m := by
    by_cases hn : decimalLength q ≤ m
    · exact hn
    · have he := Nat.pow_le_pow_right (by decide : 0 < 10)
        (show m ≤ decimalLength q - 1 by omega)
      omega
  by_cases hn : decimalLength q = m
  · exact hn
  · have he := Nat.pow_le_pow_right (by decide : 0 < 10)
      (show decimalLength q ≤ m - 1 by omega)
    omega

end PaperX07NextExit
