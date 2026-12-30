import P196.RenewalSourceObstructions.SourceRigidity.Scalars

/-! Genuine padded-reversal identities for the first trailing-zero branch. -/

namespace PaperX07Rigidity

open X07GuardBridge

theorem ten_power_split (h z : Nat) (hz : z ≤ h) :
    10 ^ h = 10 ^ z * 10 ^ (h - z) := by
  rw [← Nat.pow_add]
  congr 1
  omega

theorem U_ell_bounds (h z C ell c : Nat) (hw : 2 * z + 2 ≤ h) (hz : 0 < z)
    (hC : C < 11 * 10 ^ (h - z))
    (hsplit : C = ell * 10 ^ h + c) :
    (ell = 0 ∨ ell = 1) ∧ (ell = 1 → z = 1) := by
  have hU : 10 ≤ 10 ^ z := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < 10) (show 1 ≤ z by omega)
  have hH := ten_power_split h z (by omega)
  have hK : 0 < 10 ^ (h - z) := Nat.pow_pos (by omega)
  have h10 := Nat.mul_le_mul_right (10 ^ (h - z)) hU
  rw [← hH] at h10
  have hell : ell ≤ 1 := by
    by_cases he : ell ≤ 1
    · exact he
    · have hm := Nat.mul_le_mul_right (10 ^ h) (show 2 ≤ ell by omega)
      omega
  have honly : ell = 1 → z = 1 := by
    intro he
    by_cases hz1 : z = 1
    · exact hz1
    · have h100 : 100 ≤ 10 ^ z := by
        simpa using Nat.pow_le_pow_right (by omega : 0 < 10) (show 2 ≤ z by omega)
      have hm := Nat.mul_le_mul_right (10 ^ (h - z)) h100
      rw [← hH] at hm
      rw [he, Nat.one_mul] at hsplit
      omega
  exact ⟨by omega, honly⟩

theorem multiple_gap (U a b : Nat) (hU : 0 < U) (ha : U ∣ a) (hb : U ∣ b)
    (hab : a < b) : a + U ≤ b := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  have hxy := (Nat.mul_lt_mul_left hU).mp hab
  have hs := Nat.mul_le_mul_left U (show x + 1 ≤ y by omega)
  simpa only [Nat.mul_add, Nat.mul_one] using hs

theorem mod_add_zero_unique (m a b c : Nat) (hm : 0 < m)
    (hab : (a + b) % m = 0) (hac : (a + c) % m = 0) : b % m = c % m := by
  have h1 := Nat.mod_add_mod_eq (a := a) (b := b) (c := m)
  have h2 := Nat.mod_add_mod_eq (a := a) (b := c) (c := m)
  rw [hab, Nat.zero_add] at h1
  rw [hac, Nat.zero_add] at h2
  have ha := Nat.mod_lt a hm
  have hb := Nat.mod_lt b hm
  have hc := Nat.mod_lt c hm
  split at h1 <;> split at h2 <;> omega

/-- The leading-digit correction in `R_h(b)` is proved by the actual decimal borrow. -/
theorem U_reversal_b (h P b ell : Nat) (hh : 0 < h)
    (hP : P < 10 ^ h) (hP10 : P % 10 = 0)
    (hell : ell = 0 ∨ ell = 1) (hblocks : b + P + ell + 1 = 10 ^ h) :
    10 * paddedReverse h b + 10 * paddedReverse h P + 10 + ell * 10 ^ h =
      10 * 10 ^ h := by
  have hc := reverse_complement h P hP
  have hH10 := ten_power_units h hh
  rcases hell with he | he
  · subst ell
    have hb : b = 10 ^ h - 1 - P := by omega
    rw [hb, Nat.zero_mul, Nat.add_zero]
    omega
  · subst ell
    have hb : b + 1 = 10 ^ h - 1 - P := by omega
    have hb10 : (b + 1) % 10 ≠ 0 := by omega
    have hp := reverse_predecessor_unit (h - 1) (b + 1) hb10
    rw [show h - 1 + 1 = h by omega, Nat.add_sub_cancel, hb] at hp
    have hpow : 10 ^ h = 10 * 10 ^ (h - 1) := by
      have hs := Nat.pow_succ 10 (h - 1)
      simpa only [Nat.succ_eq_add_one, show h - 1 + 1 = h by omega, Nat.mul_comm] using hs
    rw [Nat.one_mul]
    omega

/-- The high nines in `H-c` imply the exact divisibility needed at a later return. -/
theorem U_reversal_divisibility (h z c : Nat) (hw : 2 * z + 2 ≤ h)
    (hc0 : 0 < c) (hcH : c < 10 ^ h) (hcSmall : c < 100 * 10 ^ (h - z)) :
    10 ^ z ∣ 100 * (1 + paddedReverse h (10 ^ h - c)) := by
  by_cases hz : z ≤ 2
  · refine ⟨10 ^ (2 - z) * (1 + paddedReverse h (10 ^ h - c)), ?_⟩
    have hp := ten_power_split 2 z hz
    change 100 = 10 ^ z * 10 ^ (2 - z) at hp
    rw [hp]
    ac_rfl
  · have hwidth : h - z + 2 + (z - 2) = h := by omega
    have hsmall : c - 1 < 10 ^ (h - z + 2) := by
      rw [Nat.pow_add]
      change c - 1 < 10 ^ (h - z) * 100
      omega
    have hr := reverse_high_zeros (h - z + 2) (z - 2) (c - 1) hsmall
    rw [hwidth] at hr
    have hfactor : 100 * 10 ^ (z - 2) = 10 ^ z := by
      have hp := ten_power_split z 2 (by omega)
      simpa using hp.symm
    have hdivR : 10 ^ z ∣ 100 * paddedReverse h (c - 1) := by
      refine ⟨paddedReverse (h - z + 2) (c - 1), ?_⟩
      rw [hr, ← Nat.mul_assoc, hfactor]
    have hdivH : 10 ^ z ∣ 100 * 10 ^ h := by
      refine ⟨100 * 10 ^ (h - z), ?_⟩
      rw [ten_power_split h z (by omega)]
      ac_rfl
    have hc := reverse_complement h (c - 1) (by omega)
    have he : 10 ^ h - 1 - (c - 1) = 10 ^ h - c := by omega
    rw [he] at hc
    have hs : 100 * (1 + paddedReverse h (10 ^ h - c)) +
        100 * paddedReverse h (c - 1) = 100 * 10 ^ h := by omega
    have hd := Nat.dvd_sub hdivH hdivR
    have he' : 100 * 10 ^ h - 100 * paddedReverse h (c - 1) =
        100 * (1 + paddedReverse h (10 ^ h - c)) := by omega
    rwa [he'] at hd

theorem U_reversal_near (h z P C ell c : Nat) (hw : 2 * z + 2 ≤ h)
    (hP : P < 10 ^ h) (hc0 : 0 < c) (hcH : c < 10 ^ h)
    (hC : C = ell * 10 ^ h + c) (hCP : C + P = 11 * 10 ^ (h - z)) :
    paddedReverse h (10 ^ h - c) < paddedReverse h P + 10 ^ z ∧
      paddedReverse h P < paddedReverse h (10 ^ h - c) + 10 ^ z := by
  have hH := ten_power_split h z (by omega)
  have hHmod : 10 ^ h % 10 ^ (h - z) = 0 := by
    rw [hH, Nat.mul_mod_left]
  have hmod1 := congrArg (fun x => x % 10 ^ (h - z)) hC
  simp only [Nat.add_mod, Nat.mul_mod, hHmod, Nat.mul_zero, Nat.zero_mod,
    Nat.zero_add, Nat.mod_mod] at hmod1
  have hmod2 := congrArg (fun x => x % 10 ^ (h - z)) hCP
  dsimp only at hmod2
  rw [Nat.add_mod, Nat.mul_mod_left, hmod1] at hmod2
  have hcHsum : 10 ^ h - c + c = 10 ^ h := by omega
  have hmod3 := congrArg (fun x => x % 10 ^ (h - z)) hcHsum
  dsimp only at hmod3
  rw [Nat.add_mod, hHmod] at hmod3
  have hK0 : 0 < 10 ^ (h - z) := Nat.pow_pos (by omega)
  have he : (10 ^ h - c) % 10 ^ (h - z) = P % 10 ^ (h - z) := by
    have hs := mod_add_zero_unique (10 ^ (h - z)) c P (10 ^ h - c) hK0
      (by rwa [Nat.add_mod]) (by rw [Nat.add_mod]; simpa only [Nat.add_comm] using hmod3)
    exact hs.symm
  have hr := reverse_congr_bound (h - z) z (10 ^ h - c) P
    (by simpa only [show h - z + z = h by omega] using (show 10 ^ h - c < 10 ^ h by omega))
    (by simpa only [show h - z + z = h by omega] using hP) he
  simpa only [show h - z + z = h by omega] using hr

end PaperX07Rigidity
