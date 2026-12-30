import P196.RenewalSourceObstructions.SourceRigidity.Blocks
import P196.RenewalSourceObstructions.SourceRigidity.ThirdStep

/-! Every actual nonpalindromic guarded exit supplies the exact data used by the classification. -/

namespace PaperX07Rigidity

open X07GuardBridge Lychrel196

structure CanonicalExit (h q : Nat) where
  z : Nat
  u : Nat
  δ : Nat
  P : Nat
  C : Nat
  p : Nat
  ell : Nat
  c : Nat
  a : Nat
  b : Nat
  width : 2 * z + 2 ≤ h
  unit_pos : 0 < u
  unit_digit : u % 10 ≠ 0
  delta_factor : δ = 10 ^ z * u
  delta_pos : 0 < δ
  delta_bound : δ < 10 ^ (h - z)
  delta_mod9 : δ % 9 = 0
  reverse_pos : 0 < paddedReverse h δ
  reverse_bound : paddedReverse h δ < 10 ^ (h - z)
  reverse_lower : 10 ^ (h - z - 1) ≤ paddedReverse h δ
  reverse_div : 10 ^ z ∣ paddedReverse h δ
  P_pos : 0 < P
  P_bound : P < 10 * 10 ^ (h - z)
  P_balance : P + δ = 10 * paddedReverse h δ
  P_mod9 : P % 9 = 0
  P_factor : P = 10 ^ z * p
  P_unit_pos : 0 < p
  P_unit_digit : p % 10 ≠ 0
  C_lower : 10 ^ (h - z) < C
  C_bound : C < 11 * 10 ^ (h - z)
  C_balance : C + P = 11 * 10 ^ (h - z)
  C_mod9 : C % 9 = 2
  C_div : 10 ^ z ∣ C
  C_split : C = ell * 10 ^ h + c
  low_pos : 0 < c
  low_bound : c < 10 ^ h
  head_pos : 1 ≤ a
  head_bound : a ≤ 10
  middle_bound : b < 10 ^ h
  top_balance : a * 10 ^ h + b + P + ell + 1 = 11 * 10 ^ h
  first_step : step ((10 ^ h - 1) * q) = (10 ^ h - 1) * (10 ^ h + 1 + δ)
  second_step : step (step ((10 ^ h - 1) * q)) = ThirdStep.blockNumber h a b c
  second_mod9 : ThirdStep.blockNumber h a b c % 9 = 0

set_option maxHeartbeats 2000000 in
theorem canonical_exit (h q : Nat) (hg : Guarded h q)
    (hexit : 10 ^ h ≤ quotientStep q)
    (hn : ¬ Palindrome (step ((10 ^ h - 1) * q))) : Nonempty (CanonicalExit h q) := by
  obtain ⟨hh, hlo, hA, hless, hδ0, hδH, hδ9, hfirst⟩ := actual_exit_data h q hg hexit hn
  let A := 10 ^ h - q
  let δ := paddedReverse h A - A
  change A < 10 ^ h at hA
  change A < paddedReverse h A at hless
  change 0 < δ at hδ0
  change δ < 10 ^ h at hδH
  change δ % 9 = 0 at hδ9
  change step ((10 ^ h - 1) * q) = (10 ^ h - 1) * (10 ^ h + 1 + δ) at hfirst
  obtain ⟨z, u, hu0, hu10, hδ⟩ := decimal_valuation δ hδ0
  obtain ⟨hw, _, hδK, hd0, hdK, hdlo, hdU⟩ :=
    mirror_difference_reverse_bounds h A z u hA hless hu0 hu10 hδ
  obtain ⟨hP0, hPK, hCK, hC11, hPδ, hCP, hP9, hC9, hCH, p, cp,
      hp0, hp10, hcp0, hcp10, hPfactor, hCfactor⟩ :=
    mirror_scalar_data h A z u hA hless hu0 hu10 hδ hδ9
  let P := 10 * paddedReverse h δ - δ
  let C := 11 * 10 ^ (h - z) - P
  change 0 < P at hP0
  change P < 10 * 10 ^ (h - z) at hPK
  change 10 ^ (h - z) < C at hCK
  change C < 11 * 10 ^ (h - z) at hC11
  change P + δ = 10 * paddedReverse h δ at hPδ
  change C + P = 11 * 10 ^ (h - z) at hCP
  change P % 9 = 0 at hP9
  change C % 9 = 2 at hC9
  change C % 10 ^ h ≠ 0 at hCH
  change P = 10 ^ z * p at hPfactor
  change C = 10 ^ z * cp at hCfactor
  let ell := C / 10 ^ h
  let c := C % 10 ^ h
  have hc0 : 0 < c := by dsimp [c]; omega
  have hcH : c < 10 ^ h := Nat.mod_lt _ (Nat.pow_pos (by omega))
  have hCsplit : C = ell * 10 ^ h + c := by
    have hs := Nat.mod_add_div C (10 ^ h)
    dsimp [ell, c]
    simpa only [Nat.mul_comm, Nat.add_comm] using hs.symm
  let Z := step ((10 ^ h - 1) * (10 ^ h + 1 + δ))
  have hZbalance : Z + 10 ^ h * P + C = 11 * 10 ^ h * 10 ^ h :=
    actual_second_balance h δ z u P C hw hδ0 hδH hu0 hu10 hδ hPδ hCP
  have hH100 : 100 ≤ 10 ^ h := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < 10) (show 2 ≤ h by omega)
  have hZlo : 10 ^ h * 10 ^ h < Z := by
    have hs := exit_value_gt_square (10 ^ h) δ (by omega) hδ0
    dsimp [Z, step]
    omega
  have hZhi : Z < 11 * 10 ^ h * 10 ^ h := by omega
  obtain ⟨a, b, ha0, ha10, hbH, hZblocks, hab⟩ :=
    second_block_decomposition (10 ^ h) Z P C ell c (Nat.pow_pos (by omega))
      hZlo hZhi hc0 hcH hCsplit hZbalance
  have hZ9 : ThirdStep.blockNumber h a b c % 9 = 0 := by
    have hs := congrArg (fun x => x % 9) hZbalance
    dsimp only at hs
    have hp0 : (10 ^ h * P) % 9 = 0 := by
      rw [Nat.mul_mod, ten_pow_mod9, hP9]
    have hh1 : (11 * 10 ^ h) % 9 = 2 := by
      rw [Nat.mul_mod, ten_pow_mod9]
    have hh2 : (11 * 10 ^ h * 10 ^ h) % 9 = 2 := by
      rw [Nat.mul_mod, hh1, ten_pow_mod9]
    have hmid : (Z + 10 ^ h * P) % 9 = Z % 9 := by
      rw [Nat.add_mod, hp0, Nat.add_zero, Nat.mod_mod]
    rw [Nat.add_mod, hmid, hC9, hh2] at hs
    change (Z % 9 + 2) % 9 = 2 at hs
    have hz : Z % 9 = 0 := by omega
    rw [hZblocks] at hz
    exact hz
  refine ⟨{
    z := z, u := u, δ := δ, P := P, C := C, p := p, ell := ell, c := c, a := a, b := b
    width := hw, unit_pos := hu0, unit_digit := hu10, delta_factor := hδ
    delta_pos := hδ0, delta_bound := hδK, delta_mod9 := hδ9
    reverse_pos := hd0, reverse_bound := hdK, reverse_lower := hdlo, reverse_div := hdU
    P_pos := hP0, P_bound := hPK, P_balance := hPδ, P_mod9 := hP9
    P_factor := hPfactor, P_unit_pos := hp0, P_unit_digit := hp10
    C_lower := hCK, C_bound := hC11, C_balance := hCP, C_mod9 := hC9
    C_div := ⟨cp, hCfactor⟩, C_split := hCsplit, low_pos := hc0, low_bound := hcH
    head_pos := ha0, head_bound := ha10, middle_bound := hbH, top_balance := hab
    first_step := hfirst, second_step := ?_, second_mod9 := hZ9 }⟩
  rw [hfirst]
  exact hZblocks

end PaperX07Rigidity
