import P196.RenewalSourceObstructions.SourceRigidity.Padded

/-! Exact powers of ten and the two matched outer blocks of a mirror difference. -/

namespace PaperX07Rigidity

open X07GuardBridge

theorem decimal_valuation (x : Nat) (hx : 0 < x) :
    ∃ z u, 0 < u ∧ u % 10 ≠ 0 ∧ x = 10 ^ z * u := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hu : x % 10 = 0
    · have hdiv : 0 < x / 10 := by omega
      obtain ⟨z, u, hu0, hu10, he⟩ := ih (x / 10) (by omega) hdiv
      refine ⟨z + 1, u, hu0, hu10, ?_⟩
      have hxdiv : x = 10 * (x / 10) := by omega
      rw [hxdiv, he, Nat.pow_succ]
      ac_rfl
    · exact ⟨0, x, hx, hu, by simp⟩

theorem reverse_leading_bounds (n x : Nat) :
    (x % 10) * 10 ^ n ≤ paddedReverse (n + 1) x ∧
      paddedReverse (n + 1) x < (x % 10 + 1) * 10 ^ n := by
  rw [reverse_succ]
  have hb := paddedReverse_lt n (x / 10)
  simp only [Nat.add_mul, Nat.one_mul]
  omega

theorem reverse_leading_scaled (h x : Nat) (hh : 0 < h) :
    (x % 10) * 10 ^ h ≤ 10 * paddedReverse h x ∧
      10 * paddedReverse h x < (x % 10 + 1) * 10 ^ h := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  obtain ⟨hl, hu⟩ := reverse_leading_bounds n x
  have hl' := Nat.mul_le_mul_left 10 hl
  have hu' := Nat.mul_lt_mul_of_pos_left hu (by omega : 0 < 10)
  rw [Nat.pow_succ]
  constructor
  · simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hl'
  · simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hu'

theorem reverse_block_mod (m n x : Nat) (hx : x < 10 ^ (m + n)) :
    paddedReverse (m + n) x % 10 ^ n = paddedReverse n (x / 10 ^ m) := by
  have he := reverse_blocks m n (x % 10 ^ m) (x / 10 ^ m)
    (Nat.mod_lt _ (Nat.pow_pos (by omega))) (quotient_block_lt m n x hx)
  rw [Nat.mod_add_div] at he
  rw [he, Nat.add_mod, Nat.mul_mod_right, Nat.add_zero,
    Nat.mod_eq_of_lt (paddedReverse_lt n _)]
  exact Nat.mod_eq_of_lt (paddedReverse_lt n _)

theorem one_center_fixed (z a b c : Nat)
    (ha : a < 10 ^ z) (hb : b < 10) (hc : c < 10 ^ z)
    (he : a = paddedReverse z c) :
    paddedReverse (z + (1 + z)) (a + 10 ^ z * (b + 10 * c)) =
      a + 10 ^ z * (b + 10 * c) := by
  have hbc : b + 10 * c < 10 ^ (1 + z) := by
    rw [Nat.pow_add]
    simp only [Nat.pow_one]
    omega
  rw [reverse_blocks z (1 + z) a (b + 10 * c) ha hbc]
  have hr := reverse_blocks 1 z b c (by simpa using hb) hc
  simp only [Nat.pow_one, reverse_one, Nat.mod_eq_of_lt hb] at hr
  rw [hr, he, reverse_involution z c hc, Nat.pow_add]
  simp only [Nat.pow_one, Nat.mul_add, Nat.add_mul]
  ac_rfl

/-- A positive mirror difference cannot be confined to a single central digit. -/
theorem mirror_difference_width (h A z u : Nat)
    (hA : A < 10 ^ h) (hless : A < paddedReverse h A)
    (hu : 0 < u) (he : paddedReverse h A - A = 10 ^ z * u) :
    2 * z + 2 ≤ h ∧ paddedReverse h A - A < 10 ^ (h - z) := by
  have hR := paddedReverse_lt h A
  have hdelta : 0 < paddedReverse h A - A := by omega
  have hU : 0 < 10 ^ z := Nat.pow_pos (by omega)
  have hmul : 10 ^ z ≤ 10 ^ z * u := by
    simpa using Nat.mul_le_mul_left (10 ^ z) hu
  have hzh : z < h := (Nat.pow_lt_pow_iff_right (by omega : 1 < 10)).mp (by omega)
  have hwidth : z + (h - z) = h := by omega
  have hsum : A + 10 ^ z * u = paddedReverse h A := by omega
  have hmod : A % 10 ^ z = paddedReverse h A % 10 ^ z := by
    rw [← hsum, Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
  have hr := reverse_congr_bound z (h - z) A (paddedReverse h A)
    (by simpa only [hwidth] using hA) (by simpa only [hwidth] using hR) hmod
  rw [hwidth, reverse_involution h A hA] at hr
  have hsmall : paddedReverse h A - A < 10 ^ (h - z) := by omega
  have hzh2 : z < h - z :=
    (Nat.pow_lt_pow_iff_right (by omega : 1 < 10)).mp (by omega)
  have hsplit : 2 * z + 1 ≤ h := by omega
  have hneq : h ≠ 2 * z + 1 := by
    intro hc
    have hw : h = z + (1 + z) := by omega
    let a := A % 10 ^ z
    let b := A / 10 ^ z % 10
    let c := A / 10 ^ z / 10
    have ha : a < 10 ^ z := Nat.mod_lt _ hU
    have hb : b < 10 := Nat.mod_lt _ (by omega)
    have hbc : A / 10 ^ z < 10 ^ (1 + z) :=
      quotient_block_lt z (1 + z) A (by simpa only [← hw] using hA)
    have hc' : c < 10 ^ z := by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 10)).mpr
      simpa only [Nat.pow_add, Nat.pow_one, Nat.mul_comm] using hbc
    have hd : A = a + 10 ^ z * (b + 10 * c) := by
      have h1 := Nat.mod_add_div A (10 ^ z)
      have h2 := Nat.mod_add_div (A / 10 ^ z) 10
      dsimp [a, b, c]
      rw [h2]
      exact h1.symm
    have hrm := reverse_block_mod (z + 1) z A (by
      simpa only [show z + 1 + z = h by omega] using hA)
    have hdiv : A / 10 ^ (z + 1) = c := by
      dsimp [c]
      rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
    rw [show z + 1 + z = h by omega, hdiv] at hrm
    have hae : a = paddedReverse z c := hmod.trans hrm
    have hfix := one_center_fixed z a b c ha hb hc' hae
    rw [← hd, ← hw] at hfix
    omega
  exact ⟨by omega, hsmall⟩

/-- Removing the exact low zero block also removes the matching high zero block. -/
theorem mirror_difference_reverse_bounds (h A z u : Nat)
    (hA : A < 10 ^ h) (hless : A < paddedReverse h A)
    (hu : 0 < u) (hu10 : u % 10 ≠ 0)
    (he : paddedReverse h A - A = 10 ^ z * u) :
    let δ := paddedReverse h A - A
    let d := paddedReverse h δ
    2 * z + 2 ≤ h ∧ 0 < δ ∧ δ < 10 ^ (h - z) ∧
      0 < d ∧ d < 10 ^ (h - z) ∧
      10 ^ (h - z - 1) ≤ d ∧ 10 ^ z ∣ d := by
  obtain ⟨hw, hδ⟩ := mirror_difference_width h A z u hA hless hu he
  have hU : 0 < 10 ^ z := Nat.pow_pos (by omega)
  have huBound : u < 10 ^ (h - 2 * z) := by
    have hp : 10 ^ (h - z) = 10 ^ z * 10 ^ (h - 2 * z) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [he, hp] at hδ
    exact (Nat.mul_lt_mul_left hU).mp hδ
  have hδWidth : paddedReverse h A - A < 10 ^ (h - z) := hδ
  have hd : paddedReverse h (paddedReverse h A - A) =
      10 ^ z * paddedReverse (h - 2 * z) u := by
    have hr := reverse_low_zeros z (h - z) u (by
      have hp := Nat.pow_le_pow_right (by omega : 0 < 10)
        (show h - 2 * z ≤ h - z by omega)
      omega)
    rw [show z + (h - z) = h by omega, ← he] at hr
    rw [hr]
    simpa only [show h - 2 * z + z = h - z by omega] using
      reverse_high_zeros (h - 2 * z) z u huBound
  have hd' : paddedReverse h (paddedReverse h A - A) < 10 ^ (h - z) := by
    have hr := paddedReverse_lt (h - 2 * z) u
    have hm := Nat.mul_lt_mul_of_pos_left hr hU
    rw [hd]
    simpa only [← Nat.pow_add, show z + (h - 2 * z) = h - z by omega] using hm
  have hlead := (reverse_leading_bounds (h - 2 * z - 1) u).1
  have hrpos : 10 ^ (h - 2 * z - 1) ≤ paddedReverse (h - 2 * z) u := by
    rw [show h - 2 * z - 1 + 1 = h - 2 * z by omega] at hlead
    have hm := Nat.mul_le_mul_right (10 ^ (h - 2 * z - 1))
      (show 1 ≤ u % 10 by omega)
    simp only [Nat.one_mul] at hm
    omega
  have hscaled := Nat.mul_le_mul_left (10 ^ z) hrpos
  have hp : 10 ^ z * 10 ^ (h - 2 * z - 1) = 10 ^ (h - z - 1) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [hp, ← hd] at hscaled
  dsimp only
  exact ⟨hw, by omega, hδWidth, Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) hscaled,
    hd', hscaled, ⟨paddedReverse (h - 2 * z) u, hd⟩⟩

end PaperX07Rigidity
