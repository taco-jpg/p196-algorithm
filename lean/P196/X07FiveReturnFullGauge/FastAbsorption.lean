import P196.X07FiveReturnFullGauge.Exit

/-!
Source-specific scalar absorption for the complete T5 signed-word fibre.
The first scalar successor has width h+1. Its residue modulo eleven is
ten when h is even and zero when h is odd; every scalar iterate from
time two onward has residue zero. Consequently an even-width full T5
source can occur at most once on a scalar orbit, and no full T5 source
of either parity can precede it on that same scalar orbit.

These are statements about X07GuardBridge.quotientOrbit. The original
ordinary orbit exits its fixed-exponent guard at the first addition,
so no later scalar iterate is identified here with that ordinary orbit.

The proof consumes the full-fibre source binding, the first ordinary
exit, and the existing scalar congruence and absorption APIs. Every
conclusion retains the actual scalar start; no larger-exponent ordinary
return is asserted.
-/

namespace X07FiveReturnFullGauge

open DecimalQuantitativeMass

private theorem scalar_source_length (h q : Nat) (hs : FamilySource h q) :
    decimalLength q = h := by
  obtain ⟨hh, _, A, hA, hq⟩ := hs
  have hw : h-5+5 = h := by omega
  simpa only [hq, hw] using realization_quotient_length (h-5) A hA

private theorem scalar_orbit_add (q a b : Nat) :
    X07GuardBridge.quotientOrbit q (a+b) =
      X07GuardBridge.quotientOrbit (X07GuardBridge.quotientOrbit q a) b := by
  induction b with
  | zero => simp only [Nat.add_zero, X07GuardBridge.quotientOrbit]
  | succ b ih =>
    rw [Nat.add_succ]
    change X07GuardBridge.quotientStep (X07GuardBridge.quotientOrbit q (a+b)) =
      X07GuardBridge.quotientStep
        (X07GuardBridge.quotientOrbit (X07GuardBridge.quotientOrbit q a) b)
    exact congrArg X07GuardBridge.quotientStep ih

/-- The actual first scalar successor crosses exactly one decimal-width
boundary. The lower bound is supplied by the full-fibre ordinary exit;
the upper bound uses the existing bounded padded reversal. -/
theorem familySource_scalar_successor_length (h q : Nat)
    (hs : FamilySource h q) :
    decimalLength (X07GuardBridge.quotientStep q) = h+1 := by
  have hlen := scalar_source_length h q hs
  have hexit := familySource_exits_guard h q hs
  rw [X07GuardBridge.guarded_step h q hs.2.1] at hexit
  have hlo : 10^h < X07GuardBridge.quotientStep q :=
    Nat.lt_of_mul_lt_mul_left hexit
  have hr := X07GuardBridge.paddedReverse_lt h (10^h-q)
  have hq := hs.2.1.2.1
  have hhi : X07GuardBridge.quotientStep q < 10^(h+1) := by
    unfold X07GuardBridge.quotientStep
    rw [hlen, Nat.pow_succ]
    omega
  obtain ⟨d, hd⟩ := ModularAutonomy.canonical_of_pow_bounds
    (X07GuardBridge.quotientStep q) (h+1) (by omega)
    (by simpa only [Nat.add_sub_cancel] using Nat.le_of_lt hlo) hhi
  exact decimalLength_of_canonical (X07GuardBridge.quotientStep q) d (h+1) hd

/-- The whole T5 fibre has a fixed first scalar residue at each parity,
even though the odd-width source residue need not be fixed. -/
theorem familySource_scalar_successor_mod11 (h q : Nat)
    (hs : FamilySource h q) :
    X07GuardBridge.quotientStep q % 11 =
      if h % 2 = 0 then 10 else 0 := by
  have hm := X07QuotientMod11.quotientStep_mod11 q hs.2.1.1
  rw [X07QuotientAbsorption.quotientStep_eq_guard q hs.2.1.1,
    scalar_source_length h q hs] at hm
  by_cases heven : h % 2 = 0
  · have hf := familySource_even_mod11 h q hs heven
    simp only [if_pos heven] at hm ⊢
    omega
  · simpa only [if_neg heven] using hm

/-- Every full T5 source reaches the scalar multiple-of-eleven invariant
by its second iterate, improving the general charge-two bound of six. -/
theorem familySource_scalar_two_dvd11 (h q : Nat)
    (hs : FamilySource h q) :
    11 ∣ X07GuardBridge.quotientOrbit q 2 := by
  change 11 ∣ X07GuardBridge.quotientStep (X07GuardBridge.quotientStep q)
  have hp : 0 < X07GuardBridge.quotientStep q :=
    Nat.lt_trans hs.2.1.1 (X07GuardBridge.quotientStep_gt q)
  by_cases heven : h % 2 = 0
  · have hm := X07QuotientMod11.quotientStep_mod11
      (X07GuardBridge.quotientStep q) hp
    rw [X07QuotientAbsorption.quotientStep_eq_guard _ hp,
      familySource_scalar_successor_length h q hs] at hm
    have hodd : (h+1) % 2 ≠ 0 := by omega
    apply Nat.dvd_of_mod_eq_zero
    simpa only [if_neg hodd] using hm
  · have hfirst : 11 ∣ X07GuardBridge.quotientStep q := by
      apply Nat.dvd_of_mod_eq_zero
      simpa only [if_neg heven] using familySource_scalar_successor_mod11 h q hs
    have hz := X07QuotientMod11.quotientStep_preserves_dvd11
      (X07GuardBridge.quotientStep q) hfirst
    rw [X07QuotientAbsorption.quotientStep_eq_guard _ hp] at hz
    exact hz

/-- Exact positive-time scalar residues for every full T5 gauge source.
The only nonzero residue is ten at time one when the source width is even. -/
theorem familySource_positive_scalar_mod11 (h q t : Nat)
    (hs : FamilySource h q) (ht : 0 < t) :
    X07GuardBridge.quotientOrbit q t % 11 =
      if t = 1 ∧ h % 2 = 0 then 10 else 0 := by
  by_cases htime : t = 1
  · subst t
    simpa [X07GuardBridge.quotientOrbit] using
      familySource_scalar_successor_mod11 h q hs
  · have ht2 : 2 ≤ t := by omega
    have hp : 0 < X07GuardBridge.quotientOrbit q 2 := by
      have hg := X07GuardBridge.quotientOrbit_growth q 2
      have hq := hs.2.1.1
      omega
    have hz := X07QuotientMod11.quotientOrbit_preserves_dvd11
      (X07GuardBridge.quotientOrbit q 2) (t-2)
      (familySource_scalar_two_dvd11 h q hs)
    rw [X07QuotientAbsorption.quotientOrbit_eq_guard _ (t-2) hp] at hz
    have hadd := scalar_orbit_add q 2 (t-2)
    rw [show 2+(t-2)=t by omega] at hadd
    rw [← hadd] at hz
    have hm := Nat.mod_eq_zero_of_dvd hz
    simpa [htime] using hm

/-- A full T5 scalar source of either parity excludes every positive
later even-width full T5 source on the same untruncated scalar orbit. -/
theorem familySource_scalar_no_later_even_family (h q k t : Nat)
    (hs : FamilySource h q) (heven : k % 2 = 0) (ht : 0 < t) :
    ¬ FamilySource k (X07GuardBridge.quotientOrbit q t) := by
  intro hs'
  have hf := familySource_even_mod11 k _ hs' heven
  have hm := familySource_positive_scalar_mod11 h q t hs ht
  split at hm <;> omega

/-- The even-width source has residue ten at the following scalar time,
so the general absorption-by-six theorem excludes source time five too. -/
theorem full_even_source_ancestry_bound_five (u t h : Nat)
    (hu : 0 < u) (hc : u % 9 = 2) (heven : h % 2 = 0)
    (hs : FamilySource h (X07GuardBridge.quotientOrbit u t)) : t < 5 := by
  by_cases ht : t < 5
  · exact ht
  · have hz := X07QuotientAbsorption.guard_quotientOrbit_dvd11_of_six_le
      u (t+1) hu hc (by omega)
    have hm := Nat.mod_eq_zero_of_dvd hz
    change X07GuardBridge.quotientStep
      (X07GuardBridge.quotientOrbit u t) % 11 = 0 at hm
    have hf := familySource_scalar_successor_mod11
      h (X07GuardBridge.quotientOrbit u t) hs
    simp only [if_pos heven] at hf
    omega

/-- An even-width full T5 occurrence is before scalar time five, has no
earlier full T5 occurrence of any width, and is the unique even-width
full T5 occurrence on the entire same scalar orbit. -/
theorem full_even_source_first_unique_before_five (u t k : Nat)
    (hu : 0 < u) (hc : u % 9 = 2) (heven : k % 2 = 0)
    (hs : FamilySource k (X07GuardBridge.quotientOrbit u t)) :
    t < 5 ∧
    (∀ s h, s < t → ¬ FamilySource h (X07GuardBridge.quotientOrbit u s)) ∧
    (∀ s h, h % 2 = 0 → FamilySource h (X07GuardBridge.quotientOrbit u s) →
      s = t) := by
  have hfirst : ∀ s h, s < t →
      ¬ FamilySource h (X07GuardBridge.quotientOrbit u s) := by
    intro s h hst hsource
    have hnone := familySource_scalar_no_later_even_family
      h (X07GuardBridge.quotientOrbit u s) k (t-s) hsource heven (by omega)
    have hadd := scalar_orbit_add u s (t-s)
    rw [show s+(t-s)=t by omega] at hadd
    apply hnone
    simpa only [hadd] using hs
  refine ⟨full_even_source_ancestry_bound_five u t k hu hc heven hs, hfirst, ?_⟩
  intro s h heven' hsource
  by_cases hst : s < t
  · exact False.elim (hfirst s h hst hsource)
  · by_cases hts : t < s
    · have hnone := familySource_scalar_no_later_even_family
        k (X07GuardBridge.quotientOrbit u t) h (s-t) hs heven' (by omega)
      have hadd := scalar_orbit_add u t (s-t)
      rw [show t+(s-t)=s by omega] at hadd
      apply False.elim
      apply hnone
      simpa only [hadd] using hsource
    · omega

end X07FiveReturnFullGauge

#print axioms X07FiveReturnFullGauge.familySource_scalar_successor_length
#print axioms X07FiveReturnFullGauge.familySource_scalar_successor_mod11
#print axioms X07FiveReturnFullGauge.familySource_scalar_two_dvd11
#print axioms X07FiveReturnFullGauge.familySource_positive_scalar_mod11
#print axioms X07FiveReturnFullGauge.familySource_scalar_no_later_even_family
#print axioms X07FiveReturnFullGauge.full_even_source_ancestry_bound_five
#print axioms X07FiveReturnFullGauge.full_even_source_first_unique_before_five
