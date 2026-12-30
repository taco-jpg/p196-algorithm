import P196.RenewalSourceObstructions.SourceRigidity.SecondStep
import P196.RenewalSourceObstructions.SourceRigidity.UReversal

/-! The unrestricted larger-repunit divisor classification at the first actual guard exit. -/

namespace PaperX07SecondDivisors

open X07GuardBridge PaperX07Rigidity Lychrel196 DecimalQuantitativeMass

private theorem first_factor_arithmetic (H T F Q : Int)
    (hH : 10 ≤ H) (hT : 10 ≤ T) (hF0 : 0 < F) (hF : F < 2 * H) (hQ0 : 0 < Q)
    (he : (H - 1) * F = (H * T - 1) * Q) :
    Q + H = F ∧ (T - 1) * Q = H - 1 := by
  have hHT := Int.mul_le_mul_of_nonneg_left hT (show 0 ≤ H by omega)
  have hQF : Q < F := by
    by_cases hh : Q < F
    · exact hh
    · have hm := Int.mul_lt_mul_of_pos_right (show H - 1 < H * T - 1 by omega) hF0
      have hn := Int.mul_le_mul_of_nonneg_left (show F ≤ Q by omega)
        (show 0 ≤ H * T - 1 by omega)
      rw [← he] at hn
      omega
  let r := F - T * Q
  have hr : H * r = F - Q := by
    dsimp [r]
    simp only [Int.mul_sub, Int.sub_mul, Int.one_mul, Int.mul_assoc] at he ⊢
    omega
  have hr0 : 0 < r := by
    by_cases hh : 0 < r
    · exact hh
    · have hm := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ H by omega) (show r ≤ 0 by omega)
      omega
  have hr2 : r < 2 := by
    by_cases hh : r < 2
    · exact hh
    · have hm := Int.mul_le_mul_of_nonneg_left (show 2 ≤ r by omega) (show 0 ≤ H by omega)
      omega
  have hr1 : r = 1 := by omega
  rw [hr1, Int.mul_one] at hr
  have hdef : F - T * Q = 1 := hr1
  refine ⟨by omega, ?_⟩
  simp only [Int.sub_mul, Int.one_mul]
  omega

set_option maxHeartbeats 2000000 in
/-- A larger repunit divides an actual first exit only in the palindromic all-nines case. -/
theorem first_factor_classification (h q k Q : Nat)
    (hg : Guarded h q) (hexit : 10 ^ h ≤ quotientStep q) (hk : h < k)
    (hfactor : step ((10 ^ h - 1) * q) = (10 ^ k - 1) * Q) :
    k = 2 * h ∧ Q = 1 ∧ Palindrome (step ((10 ^ h - 1) * q)) ∧
      step ((10 ^ h - 1) * q) = 10 ^ (2 * h) - 1 := by
  have hm := exit_full_width h q hg hexit
  obtain ⟨hh, _, hlo, hqH⟩ := guarded_digit_bounds h q hg
  rw [hm] at hh hlo hqH
  have hH : 10 ≤ 10 ^ h := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < 10) hh
  have hT : 10 ≤ 10 ^ (k - h) := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < 10) (show 1 ≤ k - h by omega)
  have hpow : 10 ^ k = 10 ^ h * 10 ^ (k - h) := ten_power_split k h (by omega)
  have hN : 0 < (10 ^ h - 1) * q := Nat.mul_pos (repunit_pos h hh) hg.1
  have hY : 0 < step ((10 ^ h - 1) * q) := by unfold step; omega
  have hQ0 : 0 < Q := by
    by_cases hQ : Q = 0
    · rw [hQ, Nat.mul_zero] at hfactor
      omega
    · omega
  have hF : quotientStep q = q + 1 + paddedReverse h (10 ^ h - q) := by
    unfold quotientStep
    rw [hm]
  have hA : 10 ^ h - q < 10 ^ h := by have := hg.1; omega
  have hRbound := paddedReverse_lt h (10 ^ h - q)
  have hFbound : quotientStep q < 2 * 10 ^ h := by omega
  have hRge : 10 ^ h - q ≤ paddedReverse h (10 ^ h - q) :=
    (exit_iff_reversal_ge h q hg.1 hg.2.1).mp (by omega)
  let δ := paddedReverse h (10 ^ h - q) - (10 ^ h - q)
  have hFδ : quotientStep q = 10 ^ h + 1 + δ := by dsimp [δ]; omega
  have hprod := hfactor
  rw [guarded_step h q hg, hpow] at hprod
  have hHI : ((10 ^ h - 1 : Nat) : Int) = (10 ^ h : Nat) - (1 : Int) := by omega
  have hHT0 : 0 < 10 ^ h * 10 ^ (k - h) := Nat.mul_pos (by omega) (by omega)
  have hHTI : ((10 ^ h * 10 ^ (k - h) - 1 : Nat) : Int) =
      (10 ^ h : Nat) * ((10 ^ (k - h) : Nat) : Int) - 1 := by omega
  have hprodI := congrArg (fun x : Nat => (x : Int)) hprod
  simp only [Int.natCast_mul, hHI, hHTI] at hprodI
  obtain ⟨hQF, hretI⟩ := first_factor_arithmetic (10 ^ h : Nat) (10 ^ (k - h) : Nat)
    (quotientStep q) Q (by omega) (by omega) (by omega) (by omega) (by omega) hprodI
  have hQδ : Q = δ + 1 := by omega
  have hret : (10 ^ (k - h) - 1) * Q = 10 ^ h - 1 := by
    rw [Nat.sub_mul, Nat.one_mul]
    simp only [Int.sub_mul, Int.one_mul] at hretI
    omega
  have hTle : 10 ^ (k - h) ≤ 10 ^ h := by
    have hs := Nat.mul_le_mul_left (10 ^ (k - h) - 1) (show 1 ≤ Q by omega)
    rw [Nat.mul_one, hret] at hs
    omega
  have hjle : k - h ≤ h := (Nat.pow_le_pow_iff_right (by omega : 1 < 10)).mp hTle
  have hjh : k - h = h := by
    by_cases he : k - h = h
    · exact he
    · have hjlt : k - h < h := by omega
      have hTlt := Nat.pow_lt_pow_of_lt (by omega : 1 < 10) hjlt
      have hδ0 : 0 < δ := by
        by_cases hd : δ = 0
        · have hQ1 : Q = 1 := by omega
          rw [hQ1, Nat.mul_one] at hret
          omega
        · omega
      have hbalance : 10 ^ (k - h) * Q = 10 ^ h + δ := by
        have ht := congrArg (fun x => x * Q)
          (show 10 ^ (k - h) - 1 + 1 = 10 ^ (k - h) by omega)
        simp only [Nat.add_mul, Nat.one_mul] at ht
        omega
      have hdH : 10 ^ (k - h) ∣ 10 ^ h :=
        ⟨10 ^ (h - (k - h)), ten_power_split h (k - h) hjle⟩
      have hdTotal : 10 ^ (k - h) ∣ 10 ^ h + δ := ⟨Q, hbalance.symm⟩
      have hdδ : 10 ^ (k - h) ∣ δ := (Nat.dvd_add_iff_right hdH).mpr hdTotal
      obtain ⟨u, hu⟩ := hdδ
      have hu0 : 0 < u := by
        by_cases he : u = 0
        · rw [he, Nat.mul_zero] at hu
          omega
        · omega
      have hless : 10 ^ h - q < paddedReverse h (10 ^ h - q) := by dsimp [δ] at hδ0; omega
      have hsmall := (mirror_difference_width h (10 ^ h - q) (k - h) u hA hless hu0 hu).2
      change δ < 10 ^ (h - (k - h)) at hsmall
      have hQK : Q ≤ 10 ^ (h - (k - h)) := by omega
      have hK10 : 10 ≤ 10 ^ (h - (k - h)) := by
        simpa using Nat.pow_le_pow_right (by omega : 0 < 10) (show 1 ≤ h - (k - h) by omega)
      have hs := Nat.mul_le_mul_left (10 ^ (k - h) - 1) hQK
      rw [hret, Nat.sub_mul, Nat.one_mul, ← ten_power_split h (k - h) hjle] at hs
      omega
  rw [hjh] at hret
  have hQ1 : Q = 1 := by
    have he : (10 ^ h - 1) * Q = (10 ^ h - 1) * 1 := by simpa using hret
    exact Nat.mul_left_cancel (repunit_pos h hh) he
  have hδzero : δ = 0 := by omega
  have hReq : paddedReverse h (10 ^ h - q) = 10 ^ h - q := by dsimp [δ] at hδzero; omega
  have hpal : Palindrome (step ((10 ^ h - 1) * q)) :=
    (step_repunit_mul_palindrome_iff h h q hh (by omega) hlo hg.2.1).mpr ⟨rfl, hReq⟩
  exact ⟨by omega, hQ1, hpal, palindrome_exit_value h q hh hlo hg.2.1 hpal⟩

/-- The complete first-exit divisor census, with the converse supplied by the all-nines identity. -/
theorem larger_first_repunit_divisor_iff (h q k : Nat)
    (hg : Guarded h q) (hexit : 10 ^ h ≤ quotientStep q) (hk : h < k) :
    (10 ^ k - 1) ∣ step ((10 ^ h - 1) * q) ↔
      k = 2 * h ∧ Palindrome (step ((10 ^ h - 1) * q)) := by
  constructor
  · rintro ⟨Q, hfactor⟩
    have hs := first_factor_classification h q k Q hg hexit hk hfactor
    exact ⟨hs.1, hs.2.2.1⟩
  · rintro ⟨hk2, hpal⟩
    have hm := exit_full_width h q hg hexit
    obtain ⟨hh, _, hlo, _⟩ := guarded_digit_bounds h q hg
    rw [hm] at hh hlo
    have he := palindrome_exit_value h q hh hlo hg.2.1 hpal
    rw [he, hk2]
    exact Nat.dvd_refl _

end PaperX07SecondDivisors
