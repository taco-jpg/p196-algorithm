import P196.Dynamics.RepunitQuotients.OrdinaryBridge.Guard
import P196.Dynamics.RepunitQuotients.Mod11.Basic

/-!
Every positive charge-two X07 scalar orbit is divisible by eleven by time six.
For each finite prefix choose a sufficiently large odd auxiliary exponent.
The existing guarded bridge embeds that prefix into an ordinary decimal orbit;
the existing six-step ordinary-orbit theorem then supplies divisibility.
This auxiliary exponent is not asserted to remain valid for an infinite orbit.
-/

namespace X07QuotientAbsorption

theorem quotientStep_eq_guard (q : Nat) (hq : 0 < q) :
    X07QuotientMod11.quotientStep q = X07GuardBridge.quotientStep q := by
  rw [X07QuotientMod11.quotientStep_eq q hq]
  rfl

/-- The zero convention in the two total maps makes no difference to positive orbits. -/
theorem quotientOrbit_eq_guard (q t : Nat) (hq : 0 < q) :
    X07QuotientMod11.quotientOrbit q t = X07GuardBridge.quotientOrbit q t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change X07QuotientMod11.quotientStep (X07QuotientMod11.quotientOrbit q t) =
      X07GuardBridge.quotientStep (X07GuardBridge.quotientOrbit q t)
    rw [ih]
    have hp := X07GuardBridge.quotientOrbit_growth q t
    exact quotientStep_eq_guard _ (by omega)

theorem guard_quotientOrbit_le (q i j : Nat) (hij : i ≤ j) :
    X07GuardBridge.quotientOrbit q i ≤ X07GuardBridge.quotientOrbit q j := by
  induction j generalizing i with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    exact Nat.le_refl _
  | succ j ih =>
    by_cases hi : i ≤ j
    · have hprev := ih i hi
      have hnext := X07GuardBridge.quotientStep_gt (X07GuardBridge.quotientOrbit q j)
      change X07GuardBridge.quotientOrbit q i ≤
        X07GuardBridge.quotientStep (X07GuardBridge.quotientOrbit q j)
      omega
    · have he : i = j+1 := by omega
      subst i
      exact Nat.le_refl _

/-- Every finite scalar prefix admits an actual guarded embedding at an odd exponent. -/
theorem odd_exponent_embedding (q t : Nat) (hq : 0 < q) (hc : q % 9 = 2) :
    ∃ h, 0 < h ∧ h % 2 = 1 ∧
      (∀ j, j < t → X07GuardBridge.Guarded h (X07GuardBridge.quotientOrbit q j)) ∧
      Lychrel196.orbit ((10^h-1)*q) t =
        (10^h-1)*X07GuardBridge.quotientOrbit q t := by
  let h := 2 * X07GuardBridge.quotientOrbit q t + 1
  have hh : 0 < h := by dsimp [h]; omega
  have hodd : h % 2 = 1 := by dsimp [h]; omega
  have hg : ∀ j, j < t → X07GuardBridge.Guarded h (X07GuardBridge.quotientOrbit q j) := by
    intro j hj
    have hres := X07GuardBridge.quotientOrbit_mod9 q j hq hc
    have hle := guard_quotientOrbit_le q j t (by omega)
    have hpow : h < 10^h := Nat.lt_pow_self (by decide : 1 < 10)
    have hwidth : X07GuardBridge.quotientOrbit q j < 10^h := by
      dsimp [h] at *
      omega
    exact ⟨hres.1, hwidth, hres.2⟩
  exact ⟨h, hh, hodd, hg, X07GuardBridge.guarded_orbit_eq h q t hg⟩

/-- The untruncated scalar map enters the multiple-of-eleven invariant by step six. -/
theorem guard_quotientOrbit_dvd11_of_six_le (q t : Nat)
    (hq : 0 < q) (hc : q % 9 = 2) (ht : 6 ≤ t) :
    11 ∣ X07GuardBridge.quotientOrbit q t := by
  obtain ⟨h, hh, hodd, _, heq⟩ := odd_exponent_embedding q t hq hc
  have hp := X07GuardBridge.repunit_pos h hh
  have hordinary := AstraModular.orbit_mod11_eq_zero_of_six_le
    ((10^h-1)*q) t (Nat.mul_pos hp hq) ht
  rw [heq] at hordinary
  have hpow := X07QuotientMod11.ten_pow_mod11 h
  have hne : h % 2 ≠ 0 := by omega
  simp only [if_neg hne] at hpow
  have hfactor : (10^h-1) % 11 = 9 := by omega
  rw [Nat.mul_mod, hfactor] at hordinary
  have hbound := Nat.mod_lt (X07GuardBridge.quotientOrbit q t) (by decide : 0 < 11)
  apply Nat.dvd_of_mod_eq_zero
  omega

/-- The same uniform bound for the previously formalized total scalar map. -/
theorem quotientOrbit_dvd11_of_six_le (q t : Nat)
    (hq : 0 < q) (hc : q % 9 = 2) (ht : 6 ≤ t) :
    11 ∣ X07QuotientMod11.quotientOrbit q t := by
  rw [quotientOrbit_eq_guard q t hq]
  exact guard_quotientOrbit_dvd11_of_six_le q t hq hc ht

theorem quotientOrbit_six_dvd11 (q : Nat) (hq : 0 < q) (hc : q % 9 = 2) :
    11 ∣ X07QuotientMod11.quotientOrbit q 6 :=
  quotientOrbit_dvd11_of_six_le q 6 hq hc (by decide)

/-- The original five-step source has at most five scalar ancestors in a charge-two orbit. -/
theorem original_five_source_ancestry_bound (q t h : Nat)
    (hq : 0 < q) (hc : q % 9 = 2) (hh : 5 ≤ h)
    (heq : X07QuotientMod11.quotientOrbit q t = 9*10^(h-1)-52) : t < 6 := by
  by_cases ht : t < 6
  · exact ht
  · have h11 := quotientOrbit_dvd11_of_six_le q t hq hc (by omega)
    have hz := Nat.mod_eq_zero_of_dvd h11
    rw [heq] at hz
    have hs := X07QuotientMod11.five_source_mod11 h hh
    split at hs <;> omega

end X07QuotientAbsorption

#print axioms X07QuotientAbsorption.odd_exponent_embedding
#print axioms X07QuotientAbsorption.guard_quotientOrbit_dvd11_of_six_le
#print axioms X07QuotientAbsorption.quotientOrbit_dvd11_of_six_le
#print axioms X07QuotientAbsorption.quotientOrbit_six_dvd11
#print axioms X07QuotientAbsorption.original_five_source_ancestry_bound
