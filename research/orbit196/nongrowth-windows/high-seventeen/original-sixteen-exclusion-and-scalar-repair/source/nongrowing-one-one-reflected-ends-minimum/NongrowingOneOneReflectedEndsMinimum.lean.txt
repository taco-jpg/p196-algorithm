import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED. A current-column obstruction used by the original
[1,7,16] earlier-history complement. The SAME three rows and two maps are
retained. No future guard, positive index, later map, or third nongrowth
clock is assumed. Reflected indices are literal, avoiding namespace aliases.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace P196.Direct196Nongrowth.NongrowingOneOneReflectedEndsMinimum
open DecimalDigits FoldedDecimal OverflowCarryNormalization

private theorem scalar_minimum
    (x y z a b c : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hxCarry : (x + a) / 10 = 1)
    (hy : y = (x + 1) % 10 + (x + a) % 10)
    (hz : z = (y + 1) % 10 + (y + b) % 10)
    (hzCarry : (z + c) / 10 = 1) :
    10 ≤ x := by
  by_cases hSmall : x ≤ 9
  · have hx : x = 9 := by omega
    have haOne : a = 1 := by omega
    have hyZero : y = 0 := by
      simpa only [hx, haOne] using hy
    have hbMod : b % 10 = b := Nat.mod_eq_of_lt (by omega)
    have hzSmall : z = 1 + b := by
      simpa only [hyZero, Nat.zero_add, hbMod] using hz
    have hzBound : z ≤ 2 := by omega
    omega
  · omega

/-- Lower carries1/1 and reflected end carries1/1 force the first
coefficient to be at least10 in the SAME two nongrowing transitions. -/
theorem nongrowing_one_one_reflected_ends_minimum
    (u v r : Nat → Nat) (L i : Nat)
    (hu : Admissible L u) (hv : Admissible L v)
    (hr : Admissible L r)
    (hi : i < L)
    (hUNg : carry u L = 0) (hVNg : carry v L = 0)
    (hUV : nextColumns u L i = v i)
    (hVR : nextColumns v L i = r i)
    (hLow : carry u i = 1 ∧ carry v i = 1)
    (hReflected : carry u (L - i) = 1 ∧ carry r (L - i) = 1) :
    10 ≤ u i := by
  have ha := carry_bounded u L hu.2.2.1 (L - 1 - i) (by omega)
  have hb := carry_bounded v L hv.2.2.1 (L - 1 - i) (by omega)
  have hc := carry_bounded r L hr.2.2.1 (L - 1 - i) (by omega)
  have hUCarry := (folded_carry_transition u L i hi hu.2.2.2.1).2
  have hRCarry := (folded_carry_transition r L i hi hr.2.2.2.1).2
  have hUEmit := folded_emission_no_overflow u L i hi hu.2.2.2.1 hUNg
  have hVEmit := folded_emission_no_overflow v L i hi hv.2.2.2.1 hVNg
  rw [hUV, hLow.1] at hUEmit
  rw [hVR, hLow.2] at hVEmit
  rw [hReflected.1] at hUCarry
  rw [hReflected.2] at hRCarry
  exact scalar_minimum (u i) (v i) (r i)
    (carry u (L - 1 - i)) (carry v (L - 1 - i)) (carry r (L - 1 - i))
    ha hb hc hUCarry.symm hUEmit hVEmit hRCarry.symm

#print axioms nongrowing_one_one_reflected_ends_minimum
end P196.Direct196Nongrowth.NongrowingOneOneReflectedEndsMinimum
