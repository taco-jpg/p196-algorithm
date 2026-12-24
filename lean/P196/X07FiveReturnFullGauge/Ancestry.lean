import P196.X07FiveReturnFullGauge.Main

/-!
Every even-width member of the complete T5 fibre occurs at scalar depth
less than six from any charge-two start. This strengthens the accepted canonical-source
bound by allowing every literal signed-word realization. The guarded
ordinary-orbit consumer retains the original quotient and every prior guard.

This extension consumes the full-gauge source, residue and scalar identities.
The ordinary-orbit statement retains every prior fixed-exponent guard.
-/

namespace X07FiveReturnFullGauge

/-- The six-step scalar absorption theorem applies to the full even-width
T5 fibre, without requiring the initial quotient to be divisible by eleven. -/
theorem full_even_source_ancestry_bound (u t h : Nat)
    (hu : 0 < u) (hc : u % 9 = 2) (heven : h % 2 = 0)
    (hs : FamilySource h (X07GuardBridge.quotientOrbit u t)) : t < 6 := by
  by_cases ht : t < 6
  · exact ht
  · have hd := X07QuotientAbsorption.guard_quotientOrbit_dvd11_of_six_le
      u t hu hc (by omega)
    have hz := Nat.mod_eq_zero_of_dvd hd
    have hf := familySource_even_mod11 h _ hs heven
    omega

/-- An actual fixed-exponent guarded orbit can enter the complete even-width
T5 family only during its first six scalar states. The exponent is unchanged
and no unguarded excursion is substituted for the given history. -/
theorem guarded_full_even_source_ancestry_bound (h u t q : Nat)
    (hu : 0 < u) (hc : u % 9 = 2) (heven : h % 2 = 0)
    (hg : ∀ j, j < t → X07GuardBridge.Guarded h
      (X07GuardBridge.quotientOrbit u j))
    (hs : FamilySource h q)
    (he : Lychrel196.orbit ((10^h-1)*u) t = (10^h-1)*q) : t < 6 := by
  rw [X07GuardBridge.guarded_orbit_eq h u t hg] at he
  have hp := X07GuardBridge.repunit_pos h (by have := hs.1; omega)
  have hq := Nat.eq_of_mul_eq_mul_left hp he
  apply full_even_source_ancestry_bound u t h hu hc heven
  simpa only [hq] using hs

end X07FiveReturnFullGauge

#print axioms X07FiveReturnFullGauge.full_even_source_ancestry_bound
#print axioms X07FiveReturnFullGauge.guarded_full_even_source_ancestry_bound
