import P196.X07QuotientAbsorption.Basic

/-!
# Even-width obstruction for the complete five-addition source fibre

The hypotheses use the original executable X07 scalar maps. The
literal signed-word source theorem is supplied by the separate full-gauge
component; no finite search or prior accepted proof is repeated here.

The obstruction applies to every positive quotient whose width and next
scalar value agree with the canonical T5 entrance, including every valid
digit gauge. It is specific to even widths. The existing odd-width gauge
provides a counterexample to any parity-free claim.
-/

namespace X07FiveReturnFullGauge

open DecimalQuantitativeMass

/-- The canonical five-addition source has precisely its displayed width. -/
theorem canonical_source_length (h : Nat) (hh : 5 ≤ h) :
    decimalLength (9 * 10 ^ (h - 1) - 52) = h := by
  have hp : 10000 ≤ 10 ^ (h - 1) := by
    exact Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 4 ≤ h - 1)
  have hpower : 10 ^ h = 10 ^ (h - 1) * 10 := by
    have he : Nat.succ (h - 1) = h := by omega
    simpa only [he] using Nat.pow_succ 10 (h - 1)
  have hpos : 0 < 9 * 10 ^ (h - 1) - 52 := by omega
  have hlo : 10 ^ (h - 1) < 9 * 10 ^ (h - 1) - 52 := by omega
  have hhi : 9 * 10 ^ (h - 1) - 52 < 10 ^ h := by omega
  obtain ⟨hm, hmlow, hmhigh⟩ := X07GuardBridge.decimalLength_bounds
    (9 * 10 ^ (h - 1) - 52) hpos
  apply Nat.le_antisymm
  · by_cases he : decimalLength (9 * 10 ^ (h - 1) - 52) ≤ h
    · exact he
    · have hbound := Nat.pow_le_pow_right (by decide : 0 < 10)
        (show h ≤ decimalLength (9 * 10 ^ (h - 1) - 52) - 1 by omega)
      omega
  · by_cases he : h ≤ decimalLength (9 * 10 ^ (h - 1) - 52)
    · exact he
    · have hbound := Nat.pow_le_pow_right (by decide : 0 < 10)
        (show decimalLength (9 * 10 ^ (h - 1) - 52) ≤ h - 1 by omega)
      omega

/-- At even full width, the entire scalar first-sum fibre of the canonical
T5 source has quotient residue five modulo eleven. No prescribed source
digits, gauge adjustment, or ancestry hypothesis is imposed. -/
theorem even_source_mod11_of_same_step (h q : Nat) (hh : 5 ≤ h)
    (hq : 0 < q) (hlen : decimalLength q = h) (heven : h % 2 = 0)
    (hstep : X07GuardBridge.quotientStep q =
      X07GuardBridge.quotientStep (9 * 10 ^ (h - 1) - 52)) :
    q % 11 = 5 := by
  have hp : 10000 ≤ 10 ^ (h - 1) := by
    exact Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 4 ≤ h - 1)
  have hcpos : 0 < 9 * 10 ^ (h - 1) - 52 := by omega
  have hqmod := X07QuotientMod11.quotientStep_mod11 q hq
  have hcmod := X07QuotientMod11.quotientStep_mod11
    (9 * 10 ^ (h - 1) - 52) hcpos
  rw [X07QuotientAbsorption.quotientStep_eq_guard q hq, hlen,
    if_pos heven, hstep] at hqmod
  rw [X07QuotientAbsorption.quotientStep_eq_guard _ hcpos,
    canonical_source_length h hh, if_pos heven] at hcmod
  have hcanonical := X07QuotientMod11.five_source_mod11 h hh
  rw [if_pos heven] at hcanonical
  have hsame : (2 * q) % 11 =
      (2 * (9 * 10 ^ (h - 1) - 52)) % 11 := hqmod.symm.trans hcmod
  have hsmall : (2 * (q % 11)) % 11 = 10 := by
    rw [Nat.mul_mod 2 q 11,
      Nat.mul_mod 2 (9 * 10 ^ (h - 1) - 52) 11, hcanonical] at hsame
    exact hsame
  have hbound := Nat.mod_lt q (by decide : 0 < 11)
  omega

/-- Every scalar continuation from a positive multiple of eleven avoids
the even-width T5 first-sum fibre. The time is arbitrary; this is not a
finite-horizon experiment. No unguarded ordinary orbit is identified with
the scalar orbit by this theorem. -/
theorem multiple11_scalar_no_even_five_image (u t h : Nat)
    (hu : 0 < u) (hu11 : 11 ∣ u) (hh : 5 ≤ h) (heven : h % 2 = 0)
    (hlen : decimalLength (X07GuardBridge.quotientOrbit u t) = h) :
    X07GuardBridge.quotientStep (X07GuardBridge.quotientOrbit u t) ≠
      X07GuardBridge.quotientStep (9 * 10 ^ (h - 1) - 52) := by
  intro he
  have hgrowth := X07GuardBridge.quotientOrbit_growth u t
  have hpos : 0 < X07GuardBridge.quotientOrbit u t := by omega
  have hres := even_source_mod11_of_same_step h
    (X07GuardBridge.quotientOrbit u t) hh hpos hlen heven he
  have hdiv := X07QuotientMod11.quotientOrbit_preserves_dvd11 u t hu11
  rw [X07QuotientAbsorption.quotientOrbit_eq_guard u t hu] at hdiv
  have hzero := Nat.mod_eq_zero_of_dvd hdiv
  omega

/-- The published T11 endpoint has quotient 17039. At every even exponent,
no full-width scalar iterate from that endpoint is a T5 first-sum source.
When an ordinary guarded continuation is supplied, the existing exact X07
bridge identifies these same iterates with that continuation. -/
theorem t11_scalar_no_even_five_image (t h : Nat)
    (hh : 5 ≤ h) (heven : h % 2 = 0)
    (hlen : decimalLength (X07GuardBridge.quotientOrbit 17039 t) = h) :
    X07GuardBridge.quotientStep (X07GuardBridge.quotientOrbit 17039 t) ≠
      X07GuardBridge.quotientStep (9 * 10 ^ (h - 1) - 52) := by
  exact multiple11_scalar_no_even_five_image 17039 t h
    (by decide) (by decide) hh heven hlen

#print axioms canonical_source_length
#print axioms even_source_mod11_of_same_step
#print axioms multiple11_scalar_no_even_five_image
#print axioms t11_scalar_no_even_five_image

end X07FiveReturnFullGauge
