import P196.X07FiveReturnFullGauge.Width
import P196.X07FiveReturnFullGauge.Residue
import P196.PaperX07Predecessors.DecimalBridge

/-! Full literal source binding and the original guarded T11 continuation.
All scalar statements refer to the same source quotient and ordinary sum. -/

namespace X07FiveReturnFullGauge

open Agent120.Neutral DecimalQuantitativeMass

theorem realization_scalar_step (n : Nat) (A : List Nat) (hA : Realizes n A) :
    X07GuardBridge.quotientStep (gaugeQuotient n A) =
      X07GuardBridge.quotientStep (9 * 10 ^ (n+4) - 52) := by
  have hb := realization_quotient_bounds n A hA
  have hlen := realization_quotient_length n A hA
  have hp : 10000 ≤ 10 ^ (n+4) :=
    Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 4 ≤ n+4)
  have hpow : 10 ^ (n+5) = 10 ^ (n+4) * 10 := by
    rw [show n+5 = n+4+1 by omega, Nat.pow_succ]
  have hpred : n+5-1 = n+4 := by omega
  have hcLen : decimalLength (9 * 10 ^ (n+4)-52) = n+5 := by
    simpa only [hpred] using canonical_source_length (n+5) (by omega)
  have hlo : 10 ^ (n+5-1) < 9 * 10 ^ (n+4)-52 := by rw [hpred]; omega
  have hhi : 9 * 10 ^ (n+4)-52 < 10 ^ (n+5) := by omega
  have hleft := X07GuardBridge.step_repunit_mul (n+5) (n+5) (gaugeQuotient n A)
    (by omega) (Nat.le_refl _) (by simpa only [hpred] using hb.1) hb.2
  have hright := X07GuardBridge.step_repunit_mul (n+5) (n+5)
    (9 * 10 ^ (n+4)-52) (by omega) (Nat.le_refl _) hlo hhi
  have he := realization_first_sum n A hA
  rw [X07FiveReturn.seed_formula, ← PaperX07Predecessors.decimal_step_eq,
    ← PaperX07Predecessors.decimal_step_eq, hleft, hright] at he
  have hc := Nat.eq_of_mul_eq_mul_left (X07GuardBridge.repunit_pos (n+5) (by omega)) he
  simpa only [X07GuardBridge.quotientStep, hlen, hcLen] using hc

theorem realization_even_mod11 (n : Nat) (A : List Nat)
    (hA : Realizes n A) (heven : (n+5) % 2 = 0) :
    gaugeQuotient n A % 11 = 5 := by
  have hb := realization_quotient_bounds n A hA
  have hpred : n+5-1 = n+4 := by omega
  apply even_source_mod11_of_same_step (n+5) (gaugeQuotient n A)
    (by omega) (Nat.lt_trans (Nat.pow_pos (by decide)) hb.1)
    (realization_quotient_length n A hA) heven
  simpa only [hpred] using realization_scalar_step n A hA

/-- The complete report-level T5 entrance, with the actual guarded quotient.
The existential witness is the entire bounded complement word. -/
def FamilySource (h q : Nat) : Prop :=
  5 ≤ h ∧ X07GuardBridge.Guarded h q ∧
    ∃ A : List Nat, Realizes (h-5) A ∧ gaugeQuotient (h-5) A = q

theorem canonical_family_source (n : Nat) :
    FamilySource (n+5) (9 * 10 ^ (n+4) - 52) := by
  have hA : Realizes n (reference n) := ⟨reference_bounded n, reference_signed n⟩
  have hb := realization_quotient_bounds n (reference n) hA
  rw [reference_quotient] at hb
  have hm := X07GuardBridge.ten_pow_mod9 (n+4)
  have hp : 10000 ≤ 10 ^ (n+4) :=
    Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 4 ≤ n+4)
  refine ⟨by omega, ⟨by omega, hb.2, by omega⟩, reference n, ?_, ?_⟩
  · simpa only [show n+5-5=n by omega] using hA
  · simpa only [show n+5-5=n by omega] using reference_quotient n

theorem familySource_even_mod11 (h q : Nat) (hs : FamilySource h q)
    (heven : h % 2 = 0) : q % 11 = 5 := by
  obtain ⟨hh, _, A, hA, hq⟩ := hs
  have hw : h-5+5 = h := by omega
  have hr := realization_even_mod11 (h-5) A hA (by simpa only [hw] using heven)
  simpa only [hq] using hr

theorem familySource_five_additions (h q : Nat) (hs : FamilySource h q) :
    orbit 10 ((10^h-1)*q) 5 = (10^(h+1)-1)*(11*10^(h-1)) := by
  obtain ⟨hh, _, A, hA, hq⟩ := hs
  have hw : h-5+5 = h := by omega
  have hw1 : h-5+6 = h+1 := by omega
  have hw2 : h-5+4 = h-1 := by omega
  simpa only [hw, hw1, hw2, hq] using realization_five_additions (h-5) A hA

theorem familySource_all_nonpal (h q t : Nat) (hs : FamilySource h q)
    (ht : t ≤ 5) : ¬ IsPal 10 (orbit 10 ((10^h-1)*q) t) := by
  obtain ⟨hh, _, A, hA, hq⟩ := hs
  have hw : h-5+5 = h := by omega
  simpa only [hw, hq] using realization_all_nonpal (h-5) A hA t ht

theorem multiple11_scalar_no_even_family (u t h : Nat)
    (hu : 0 < u) (hu11 : 11 ∣ u) (heven : h % 2 = 0) :
    ¬ FamilySource h (X07GuardBridge.quotientOrbit u t) := by
  intro hs
  have hf := familySource_even_mod11 h _ hs heven
  have hz := X07QuotientMod11.quotientOrbit_preserves_dvd11 u t hu11
  rw [X07QuotientAbsorption.quotientOrbit_eq_guard u t hu] at hz
  have hm := Nat.mod_eq_zero_of_dvd hz
  omega

theorem t11_scalar_no_full_five_source (h t : Nat) :
    ¬ FamilySource (2*h) (X07GuardBridge.quotientOrbit 17039 t) := by
  exact multiple11_scalar_no_even_family 17039 t (2*h)
    (by decide) (by decide) (by omega)

/-- The original ordinary trajectory is retained through every preceding
guarded step. A different unguarded bridge is not identified with this orbit. -/
theorem t11_guarded_orbit_no_full_five_source (h t q : Nat)
    (hg : ∀ j, j < t → X07GuardBridge.Guarded (2*h)
      (X07GuardBridge.quotientOrbit 17039 j))
    (hs : FamilySource (2*h) q) :
    Lychrel196.orbit ((10^(2*h)-1)*17039) t ≠ (10^(2*h)-1)*q := by
  intro he
  rw [X07GuardBridge.guarded_orbit_eq (2*h) 17039 t hg] at he
  have hp := X07GuardBridge.repunit_pos (2*h) (by have := hs.1; omega)
  have hq := Nat.eq_of_mul_eq_mul_left hp he
  apply t11_scalar_no_full_five_source h t
  simpa only [hq] using hs

end X07FiveReturnFullGauge

#print axioms X07FiveReturnFullGauge.realization_scalar_step
#print axioms X07FiveReturnFullGauge.realization_even_mod11
#print axioms X07FiveReturnFullGauge.familySource_even_mod11
#print axioms X07FiveReturnFullGauge.canonical_family_source
#print axioms X07FiveReturnFullGauge.familySource_five_additions
#print axioms X07FiveReturnFullGauge.familySource_all_nonpal
#print axioms X07FiveReturnFullGauge.multiple11_scalar_no_even_family
#print axioms X07FiveReturnFullGauge.t11_scalar_no_full_five_source
#print axioms X07FiveReturnFullGauge.t11_guarded_orbit_no_full_five_source
