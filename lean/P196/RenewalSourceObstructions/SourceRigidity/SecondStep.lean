import P196.RenewalSourceObstructions.SourceRigidity.Valuation

/-! From an actual guarded exit to the exact second ordinary addition. -/

namespace PaperX07Rigidity

open X07GuardBridge Lychrel196 DecimalQuantitativeMass

theorem exit_full_width (h q : Nat) (hg : Guarded h q)
    (hexit : 10 ^ h ≤ quotientStep q) : decimalLength q = h := by
  obtain ⟨hm, hmh, hlo, hhi⟩ := guarded_digit_bounds h q hg
  have hr := paddedReverse_lt (decimalLength q) (10 ^ decimalLength q - q)
  have hf : quotientStep q < 2 * 10 ^ decimalLength q := by
    unfold quotientStep
    omega
  by_cases he : decimalLength q = h
  · exact he
  · have hp := Nat.pow_le_pow_right (by omega : 0 < 10)
      (show decimalLength q + 1 ≤ h by omega)
    rw [Nat.pow_succ] at hp
    omega

/-- Every nonpalindromic last guarded input supplies a strictly positive mirror difference. -/
theorem actual_exit_data (h q : Nat) (hg : Guarded h q)
    (hexit : 10 ^ h ≤ quotientStep q)
    (hn : ¬ Palindrome (step ((10 ^ h - 1) * q))) :
    let A := 10 ^ h - q
    let δ := paddedReverse h A - A
    0 < h ∧ 10 ^ (h - 1) < q ∧ A < 10 ^ h ∧
      A < paddedReverse h A ∧ 0 < δ ∧ δ < 10 ^ h ∧ δ % 9 = 0 ∧
      step ((10 ^ h - 1) * q) = (10 ^ h - 1) * (10 ^ h + 1 + δ) := by
  have hm := exit_full_width h q hg hexit
  obtain ⟨hh, _, hlo, hhi⟩ := guarded_digit_bounds h q hg
  rw [hm] at hh hlo hhi
  have he : 10 ^ h ≤ q + 1 + paddedReverse h (10 ^ h - q) := by
    simpa only [quotientStep, hm] using hexit
  have hless := (nonpal_exit_iff h q hh hlo hhi he).mp hn
  have ha : 10 ^ h - q < 10 ^ h := by have := hg.1; omega
  have hr := paddedReverse_lt h (10 ^ h - q)
  have hmod := paddedReverse_mod9 h (10 ^ h - q) ha
  have hδmod : (paddedReverse h (10 ^ h - q) - (10 ^ h - q)) % 9 = 0 := by omega
  have hf := guarded_step h q hg
  have hq : quotientStep q = 10 ^ h + 1 +
      (paddedReverse h (10 ^ h - q) - (10 ^ h - q)) := by
    unfold quotientStep
    rw [hm]
    omega
  dsimp only
  exact ⟨hh, hlo, ha, hless, by omega, by omega, hδmod, by rwa [hq] at hf⟩

theorem exit_three_blocks (H δ : Nat) (hδ0 : 0 < δ) (hδH : δ < H) :
    (H - 1) * (H + 1 + δ) = (H - 1 - δ) + H * ((δ - 1) + H) := by
  have hH : H - 1 + 1 = H := by omega
  have hδ : δ - 1 + 1 = δ := by omega
  have hmul := congrArg (fun x => x * (H + 1 + δ)) hH
  have hmulδ := congrArg (fun x => H * x) hδ
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at hmul hmulδ ⊢
  omega

/-- The first unguarded integer's ordinary reversal, including all trailing-zero cases. -/
theorem exit_reverse (h δ : Nat) (hδ0 : 0 < δ) (hδH : δ < 10 ^ h) :
    reverse10 ((10 ^ h - 1) * (10 ^ h + 1 + δ)) =
      1 + 10 * (paddedReverse h (δ - 1) +
        10 ^ h * paddedReverse h (10 ^ h - 1 - δ)) := by
  rw [exit_three_blocks (10 ^ h) δ hδ0 hδH]
  have hr := ordinary_reverse_three_blocks h h 1 (10 ^ h - 1 - δ) (δ - 1) 1
    (by omega) (by omega) (by decide) (by decide) (by decide)
  simpa only [Nat.mul_one, Nat.pow_one, reverse_one, Nat.mod_eq_of_lt (by decide : 1 < 10)] using hr

/-- Exact second addition from the first exit, stated over integers to expose every subtraction. -/
theorem actual_second_step (h δ z u : Nat)
    (hw : 2 * z + 2 ≤ h) (hδ0 : 0 < δ) (hδH : δ < 10 ^ h)
    (hu : 0 < u) (hu10 : u % 10 ≠ 0) (hδ : δ = 10 ^ z * u) :
    (step ((10 ^ h - 1) * (10 ^ h + 1 + δ)) : Int) =
      11 * (10 ^ h : Nat) * (10 ^ h : Nat) -
        ((10 ^ h : Nat) - (1 : Int)) *
          (10 * (paddedReverse h δ : Int) - (δ : Int)) -
        11 * (10 ^ (h - z) : Nat) := by
  have hU : 0 < 10 ^ z := Nat.pow_pos (by omega)
  have huBound : u < 10 ^ (h - z) := by
    have hp : 10 ^ h = 10 ^ z * 10 ^ (h - z) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hδ, hp] at hδH
    exact (Nat.mul_lt_mul_left hU).mp hδH
  have hborrow := reverse_predecessor_zeros z (h - z - 1) u hu
    (by simpa only [show h - z - 1 + 1 = h - z by omega] using huBound) hu10
  rw [show z + (h - z - 1 + 1) = h by omega, ← hδ] at hborrow
  have hcomp := reverse_complement h δ hδH
  have hrev := exit_reverse h δ hδ0 hδH
  have hH0 : 0 < 10 ^ h := Nat.pow_pos (by omega)
  have hminus : ((10 ^ h - 1 : Nat) : Int) = (10 ^ h : Nat) - (1 : Int) := by omega
  have hborrowI := congrArg (fun x : Nat => (x : Int)) hborrow
  have hcompI := congrArg (fun x : Nat => (x : Int)) hcomp
  simp only [Int.natCast_add, Int.natCast_mul] at hborrowI hcompI
  have hK : (10 ^ (h - z) : Nat) = 10 * 10 ^ (h - z - 1) := by
    have hp : 10 ^ ((h - z - 1) + 1) = 10 * 10 ^ (h - z - 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    simpa only [show h - z - 1 + 1 = h - z by omega] using hp
  have hKI := congrArg (fun x : Nat => (x : Int)) hK
  simp only [Int.natCast_mul] at hKI
  have hscaled := congrArg (fun x : Int => 10 * ((10 ^ h : Nat) * x)) hcompI
  simp only [Int.mul_add, Int.mul_one, Int.mul_assoc] at hscaled
  unfold step
  rw [hrev]
  simp only [Int.natCast_add, Int.natCast_mul, hminus, Int.mul_add, Int.add_mul,
    Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul, Int.mul_assoc]
  have hcomm : (10 ^ h : Nat) * (10 * (paddedReverse h δ : Int)) =
      10 * ((10 ^ h : Nat) * (paddedReverse h δ : Int)) := by
    ac_rfl
  rw [hcomm]
  omega

end PaperX07Rigidity
