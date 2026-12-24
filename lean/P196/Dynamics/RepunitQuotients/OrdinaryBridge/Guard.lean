import P196.Dynamics.RepunitQuotients.OrdinaryBridge.Basic

/-! Canonical X07 guards and the exact ordinary orbit while the guard persists. -/
namespace X07GuardBridge
open DecimalDigits ExactLengthResidues Lychrel196 DecimalQuantitativeMass

def Guarded (h q : Nat) : Prop := 0 < q ∧ q < 10 ^ h ∧ q % 9 = 2

def quotientStep (q : Nat) : Nat :=
  q + 1 + paddedReverse (decimalLength q) (10 ^ decimalLength q - q)

theorem guarded_digit_bounds (h q : Nat) (hg : Guarded h q) :
    0 < decimalLength q ∧ decimalLength q ≤ h ∧
      10 ^ (decimalLength q - 1) < q ∧ q < 10 ^ decimalLength q := by
  obtain ⟨hm, hlo, hhi⟩ := decimalLength_bounds q hg.1
  have hlt := decimalLength_strict_lower q hg.1 hg.2.2
  have hmh : decimalLength q ≤ h := by
    by_cases hle : decimalLength q ≤ h
    · exact hle
    · have hp := Nat.pow_le_pow_right (by decide : 0 < 10)
        (show h ≤ decimalLength q - 1 by omega)
      have hh := hg.2.1
      omega
  exact ⟨hm, hmh, hlt, hhi⟩

theorem repunit_pos (h : Nat) (hh : 0 < h) : 0 < 10 ^ h - 1 := by
  have hp : 10 ≤ 10 ^ h := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 10) (show 1 ≤ h by omega)
  omega

theorem complement_mod9 (m q : Nat) (hhi : q < 10 ^ m) (hc : q % 9 = 2) :
    (10 ^ m - q) % 9 = 8 := by
  have he : (10 ^ m - q) + q = 10 ^ m := Nat.sub_add_cancel (by omega)
  have hr := congrArg (fun n => n % 9) he
  change ((10 ^ m - q) + q) % 9 = 10 ^ m % 9 at hr
  rw [Nat.add_mod, hc, ten_pow_mod9] at hr
  have hb := Nat.mod_lt (10 ^ m - q) (by decide : 0 < 9)
  omega

theorem guarded_reverse (h q : Nat) (hg : Guarded h q) :
    reverse10 ((10 ^ h - 1) * q) =
      (10 ^ h - 1) * (1 + paddedReverse (decimalLength q) (10 ^ decimalLength q - q)) := by
  obtain ⟨hm, hmh, hlo, hhi⟩ := guarded_digit_bounds h q hg
  exact reverse_repunit_mul h (decimalLength q) q hm hmh hlo hhi

theorem guarded_step (h q : Nat) (hg : Guarded h q) :
    step ((10 ^ h - 1) * q) = (10 ^ h - 1) * quotientStep q := by
  obtain ⟨hm, hmh, hlo, hhi⟩ := guarded_digit_bounds h q hg
  exact step_repunit_mul h (decimalLength q) q hm hmh hlo hhi

theorem guarded_nonpal (h q : Nat) (hg : Guarded h q) :
    ¬ Palindrome ((10 ^ h - 1) * q) := by
  obtain ⟨hm, hmh, hlo, hhi⟩ := guarded_digit_bounds h q hg
  have hp := repunit_pos h (by omega)
  have hR := paddedReverse_mod9 (decimalLength q) (10 ^ decimalLength q - q)
    (by have := hg.1; omega)
  rw [complement_mod9 (decimalLength q) q hhi hg.2.2] at hR
  intro hpal
  have he := (guarded_reverse h q hg).symm.trans hpal
  have hq := Nat.mul_left_cancel hp he
  have hr := congrArg (fun n => n % 9) hq
  simp [Nat.add_mod, hR, hg.2.2] at hr

theorem quotientStep_gt (q : Nat) : q < quotientStep q := by
  unfold quotientStep
  omega

theorem quotientStep_mod9 (q : Nat) (hq : 0 < q) (hc : q % 9 = 2) :
    quotientStep q % 9 = 2 := by
  have hb := (decimalLength_bounds q hq).2.2
  have hR := paddedReverse_mod9 (decimalLength q) (10 ^ decimalLength q - q)
    (by omega)
  rw [complement_mod9 (decimalLength q) q hb hc] at hR
  simp [quotientStep, Nat.add_mod, hc, hR]

theorem guarded_successor (h q : Nat) (hg : Guarded h q)
    (hb : quotientStep q < 10 ^ h) : Guarded h (quotientStep q) := by
  exact ⟨by have := quotientStep_gt q; omega, hb,
    quotientStep_mod9 q hg.1 hg.2.2⟩

def quotientOrbit (q : Nat) : Nat → Nat
  | 0 => q
  | t + 1 => quotientStep (quotientOrbit q t)

theorem quotientOrbit_mod9 (q t : Nat) (hq : 0 < q) (hc : q % 9 = 2) :
    0 < quotientOrbit q t ∧ quotientOrbit q t % 9 = 2 := by
  induction t with
  | zero => exact ⟨hq, hc⟩
  | succ t ih =>
    exact ⟨by have := quotientStep_gt (quotientOrbit q t); simp only [quotientOrbit]; omega,
      quotientStep_mod9 (quotientOrbit q t) ih.1 ih.2⟩

theorem guarded_orbit_eq (h q t : Nat)
    (hg : ∀ j, j < t → Guarded h (quotientOrbit q j)) :
    orbit ((10 ^ h - 1) * q) t = (10 ^ h - 1) * quotientOrbit q t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [orbit, ih (fun j hj => hg j (by omega)), guarded_step h _ (hg t (by omega))]
    rfl

theorem guarded_orbit_nonpal (h q t : Nat)
    (hg : ∀ j, j ≤ t → Guarded h (quotientOrbit q j)) :
    ¬ Palindrome (orbit ((10 ^ h - 1) * q) t) := by
  rw [guarded_orbit_eq h q t (fun j hj => hg j (by omega))]
  exact guarded_nonpal h (quotientOrbit q t) (hg t (by omega))

theorem quotientOrbit_growth (q t : Nat) : q + t ≤ quotientOrbit q t := by
  induction t with
  | zero => simp [quotientOrbit]
  | succ t ih =>
    have hs := quotientStep_gt (quotientOrbit q t)
    simp only [quotientOrbit]
    omega

/-- The fixed-exponent guard cannot itself be an infinite-orbit certificate. -/
theorem fixed_exponent_guard_fails (h q : Nat) :
    ¬ Guarded h (quotientOrbit q (10 ^ h)) := by
  have hg := quotientOrbit_growth q (10 ^ h)
  intro hs
  have hh := hs.2.1
  omega

#print axioms guarded_reverse
#print axioms guarded_step
#print axioms guarded_nonpal
#print axioms quotientStep_mod9
#print axioms guarded_orbit_eq
#print axioms guarded_orbit_nonpal
#print axioms fixed_exponent_guard_fails

end X07GuardBridge
