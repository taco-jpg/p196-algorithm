import P196.RenewalSourceObstructions.SourceRigidity.SecondStep

/-! Bounds and exact trailing-zero information for the scalar blocks of an actual exit. -/

namespace PaperX07Rigidity

open X07GuardBridge

theorem ten_power_units (n : Nat) (hn : 0 < n) : 10 ^ n % 10 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.pow_succ, Nat.mul_mod_left]

theorem exact_power_remainder_nonzero (h z x u : Nat) (hzh : z < h)
    (hu10 : u % 10 ≠ 0) (hx : x = 10 ^ z * u) : x % 10 ^ h ≠ 0 := by
  intro hr
  obtain ⟨w, hw⟩ := Nat.dvd_of_mod_eq_zero hr
  have hpow : 10 ^ h = 10 ^ z * 10 ^ (h - z) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [hx, hpow, Nat.mul_assoc] at hw
  have hu := Nat.mul_left_cancel (Nat.pow_pos (by omega : 0 < 10)) hw
  have hp := ten_power_units (h - z) (by omega)
  rw [hu, Nat.mul_mod, hp, Nat.zero_mul, Nat.zero_mod] at hu10
  exact hu10 rfl

theorem exact_power_divisor_exponent (z j Q : Nat) (hQ : Q % 10 ≠ 0)
    (hd : 10 ^ z ∣ 10 ^ j * Q) : z ≤ j := by
  by_cases hzj : z ≤ j
  · exact hzj
  · obtain ⟨w, hw⟩ := hd
    have hpow : 10 ^ z = 10 ^ j * 10 ^ (z - j) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hpow, Nat.mul_assoc] at hw
    have he := Nat.mul_left_cancel (Nat.pow_pos (by omega : 0 < 10)) hw
    have hp := ten_power_units (z - j) (by omega)
    rw [he, Nat.mul_mod, hp, Nat.zero_mul, Nat.zero_mod] at hQ
    contradiction

/-- The paper's `P` and `C` both have precisely the mirror difference's trailing-zero count. -/
theorem mirror_scalar_data (h A z u : Nat)
    (hA : A < 10 ^ h) (hless : A < paddedReverse h A)
    (hu : 0 < u) (hu10 : u % 10 ≠ 0)
    (he : paddedReverse h A - A = 10 ^ z * u)
    (hδ9 : (paddedReverse h A - A) % 9 = 0) :
    let δ := paddedReverse h A - A
    let d := paddedReverse h δ
    let K := 10 ^ (h - z)
    let P := 10 * d - δ
    let C := 11 * K - P
    0 < P ∧ P < 10 * K ∧ K < C ∧ C < 11 * K ∧
      P + δ = 10 * d ∧ C + P = 11 * K ∧
      P % 9 = 0 ∧ C % 9 = 2 ∧ C % 10 ^ h ≠ 0 ∧
      ∃ p c, 0 < p ∧ p % 10 ≠ 0 ∧ 0 < c ∧ c % 10 ≠ 0 ∧
        P = 10 ^ z * p ∧ C = 10 ^ z * c := by
  let δ := paddedReverse h A - A
  let d := paddedReverse h δ
  let U := 10 ^ z
  let K := 10 ^ (h - z)
  let R := 10 ^ (h - 2 * z)
  let P := 10 * d - δ
  let C := 11 * K - P
  have hδU : δ = U * u := he
  obtain ⟨hw, hδ0, hδK, hd0, hdK, hdlo, hdU⟩ :=
    mirror_difference_reverse_bounds h A z u hA hless hu hu10 he
  change 0 < δ at hδ0
  change δ < K at hδK
  change 0 < d at hd0
  change d < K at hdK
  change U ∣ d at hdU
  obtain ⟨v, hdv⟩ := hdU
  have hU : 0 < U := Nat.pow_pos (by omega)
  have hKR : K = U * R := by
    dsimp [K, U, R]
    rw [← Nat.pow_add]
    congr 1
    omega
  have huR : u < R := by
    rw [hδU, hKR] at hδK
    exact (Nat.mul_lt_mul_left hU).mp hδK
  have hvR : v < R := by
    rw [hdv, hKR] at hdK
    exact (Nat.mul_lt_mul_left hU).mp hdK
  have hK10 : K = 10 * 10 ^ (h - z - 1) := by
    have hp := Nat.pow_succ 10 (h - z - 1)
    simpa only [Nat.succ_eq_add_one, show h - z - 1 + 1 = h - z by omega,
      Nat.mul_comm, K] using hp
  have hdlo' : K ≤ 10 * d := by
    have hs := Nat.mul_le_mul_left 10 hdlo
    simpa only [← hK10] using hs
  have hup : u < 10 * v := by
    have hs : U * u < U * (10 * v) := by
      have hh : U * (10 * v) = 10 * d := by rw [hdv]; ac_rfl
      rw [hh, ← hδU]
      omega
    exact (Nat.mul_lt_mul_left hU).mp hs
  let p := 10 * v - u
  have hpu : p + u = 10 * v := by dsimp [p]; omega
  have hp0 : 0 < p := by dsimp [p]; omega
  have hpR : p < 10 * R := by dsimp [p]; omega
  have hp10 : p % 10 ≠ 0 := by omega
  have hP : P = U * p := by
    have hs := congrArg (fun a => U * a) hpu
    simp only [Nat.mul_add] at hs
    have ht : U * (10 * v) = 10 * d := by rw [hdv]; ac_rfl
    rw [ht, ← hδU] at hs
    dsimp [P]
    omega
  have hP0 : 0 < P := by rw [hP]; exact Nat.mul_pos hU hp0
  have hPK : P < 10 * K := by
    have hs := Nat.mul_lt_mul_of_pos_left hpR hU
    rw [hP, hKR]
    simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hs
  have hCP : C + P = 11 * K := by dsimp [C]; omega
  have hCK : K < C := by omega
  have hC11 : C < 11 * K := by omega
  let c := 11 * R - p
  have hcp : c + p = 11 * R := by dsimp [c]; omega
  have hc0 : 0 < c := by dsimp [c]; omega
  have hR10 : R % 10 = 0 := ten_power_units (h - 2 * z) (by omega)
  have hc10 : c % 10 ≠ 0 := by omega
  have hC : C = U * c := by
    have hs := congrArg (fun a => U * a) hcp
    simp only [Nat.mul_add] at hs
    have ht : U * (11 * R) = 11 * K := by rw [hKR]; ac_rfl
    rw [ht, ← hP] at hs
    omega
  have hPδ : P + δ = 10 * d := by dsimp [P]; omega
  have hd9 := paddedReverse_mod9 h δ (by
    have hr := paddedReverse_lt h A
    dsimp [δ]
    omega)
  change δ % 9 = 0 at hδ9
  change d % 9 = δ % 9 at hd9
  have hP9 : P % 9 = 0 := by omega
  have hK9 : K % 9 = 1 := ten_pow_mod9 (h - z)
  have hC9 : C % 9 = 2 := by omega
  have hCH := exact_power_remainder_nonzero h z C c (by omega) hc10 hC
  exact ⟨hP0, hPK, hCK, hC11, hPδ, hCP, hP9, hC9, hCH,
    p, c, hp0, hp10, hc0, hc10, hP, hC⟩

end PaperX07Rigidity
