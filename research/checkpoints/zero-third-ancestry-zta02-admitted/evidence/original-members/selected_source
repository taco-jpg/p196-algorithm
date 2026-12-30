import P196.Direct196Nongrowth.KFourUnitFourPreviousImageCore

/-!
The actual predecessor of a canonical 6/9/0 paired prefix.
The incoming width mode is derived from the SAME numeric edge.
SOURCE_ONLY_UNCOMPILED. This does not prove an ordering of later cuts.
-/
namespace Direct196Nongrowth.KFourUnitFourZeroThirdAncestryCore

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open SevenColumnKernel.PalindromeBridge
open Direct196Nongrowth.KFourUnitFourPreviousImageCore

set_option autoImplicit false
set_option Elab.async false

/-- All three source coefficients, all six inner carry ports, and both
actual target digits at each of the first three paired columns. -/
structure SixNineZeroPorts (q v : Nat → Nat) (H : Nat) : Prop where
  outer : q 0 = 3
  second : q 1 = 4
  third : q 2 = 10
  low1 : carry q 1 = 0
  low2 : carry q 2 = 0
  low3 : carry q 3 = 1
  back1 : carry q (H - 1) = 0
  back2 : carry q (H - 2) = 1
  back3 : carry q (H - 3) = 0
  digit0 : v 0 = 3
  digit_last : v (H - 1) = 3
  digit1 : v 1 = 4
  digit_penultimate : v (H - 2) = 5
  digit2 : v 2 = 0
  digit_third_high : v (H - 3) = 0

private theorem nongrowing_ports (q v : Nat → Nat) (H : Nat)
    (ha : Admissible H q) (hH : 5 ≤ H) (hc : carry q H = 0)
    (hout : ∀ i, i < H → output q i = v i)
    (h0 : columnSum v H 0 = 6) (h1 : columnSum v H 1 = 9)
    (h2 : columnSum v H 2 = 0) : SixNineZeroPorts q v H := by
  have cb := carry_bounded q H ha.2.2.1
  have c1b := cb 1 (by omega)
  have c2b := cb 2 (by omega)
  have c3b := cb 3 (by omega)
  have b1b := cb (H - 1) (by omega)
  have b2b := cb (H - 2) (by omega)
  have b3b := cb (H - 3) (by omega)
  have e0 := column_equation q 0
  have eh0 := column_equation q (H - 1)
  have sym0 := ha.2.2.2.1 0 (by omega)
  have ix0 : H - 1 + 1 = H := by omega
  simp only [Nat.sub_zero] at sym0
  have cz : carry q 0 = 0 := rfl
  rw [hout 0 (by omega), cz] at e0
  simp only [Nat.zero_add, Nat.add_zero] at e0
  rw [hout (H - 1) (by omega), ix0, hc, ← sym0] at eh0
  simp only [Nat.mul_zero, Nat.add_zero] at eh0
  have sum0 : v 0 + v (H - 1) = 6 := by
    simpa only [columnSum, reflected, Nat.sub_zero] using h0
  have p0 : q 0 = 3 ∧ carry q 1 = 0 ∧ carry q (H - 1) = 0 ∧
      v 0 = 3 ∧ v (H - 1) = 3 := by omega
  rcases p0 with ⟨q0, c1, b1, v0, vh0⟩
  have ix1 : H - 1 - 1 = H - 2 := by omega
  have ix1n : H - 2 + 1 = H - 1 := by omega
  have e1 := column_equation q 1
  have eh1 := column_equation q (H - 2)
  have sym1 := ha.2.2.2.1 1 (by omega)
  rw [ix1] at sym1
  rw [hout 1 (by omega), c1] at e1
  simp only [Nat.reduceAdd, Nat.add_zero] at e1
  rw [hout (H - 2) (by omega), ix1n, b1, ← sym1] at eh1
  simp only [Nat.mul_zero, Nat.add_zero] at eh1
  have sum1 : v 1 + v (H - 2) = 9 := by
    simpa only [columnSum, reflected, ix1] using h1
  have p1 : q 1 = 4 ∧ carry q 2 = 0 ∧ carry q (H - 2) = 1 ∧
      v 1 = 4 ∧ v (H - 2) = 5 := by omega
  rcases p1 with ⟨q1, c2, b2, v1, vh1⟩
  have ix2 : H - 1 - 2 = H - 3 := by omega
  have ix2n : H - 3 + 1 = H - 2 := by omega
  have e2 := column_equation q 2
  have eh2 := column_equation q (H - 3)
  have sym2 := ha.2.2.2.1 2 (by omega)
  rw [ix2] at sym2
  rw [hout 2 (by omega), c2] at e2
  simp only [Nat.reduceAdd, Nat.add_zero] at e2
  rw [hout (H - 3) (by omega), ix2n, b2, ← sym2] at eh2
  simp only [Nat.mul_one] at eh2
  have sum2 : v 2 + v (H - 3) = 0 := by
    simpa only [columnSum, reflected, ix2] using h2
  have p2 : q 2 = 10 ∧ carry q 3 = 1 ∧ carry q (H - 3) = 0 ∧
      v 2 = 0 ∧ v (H - 3) = 0 := by omega
  rcases p2 with ⟨q2, c3, b3, v2, vh2⟩
  exact ⟨q0, q1, q2, c1, c2, c3, b1, b2, b3,
    v0, vh0, v1, vh1, v2, vh2⟩

private theorem growing_impossible (q v : Nat → Nat) (H : Nat)
    (ha : Admissible H q) (hH : 4 ≤ H) (hc : carry q H = 1)
    (hout : ∀ i, i < H + 1 → extended q H i = v i)
    (h0 : columnSum v (H + 1) 0 = 6)
    (h1 : columnSum v (H + 1) 1 = 9)
    (h2 : columnSum v (H + 1) 2 = 0) : False := by
  have cb := carry_bounded q H ha.2.2.1
  have c1b := cb 1 (by omega)
  have c2b := cb 2 (by omega)
  have b1b := cb (H - 1) (by omega)
  have b2b := cb (H - 2) (by omega)
  have hlow : ∀ i, i < H → output q i = v i := by
    intro i hi
    simpa only [extended, if_pos hi] using hout i (by omega)
  have htop : v H = 1 := by
    have h := hout H (by omega)
    simpa only [extended, Nat.lt_irrefl, if_false, hc] using h.symm
  have sum0 : v 0 + 1 = 6 := by
    simpa only [columnSum, reflected, Nat.add_sub_cancel, Nat.sub_zero, htop] using h0
  have v0 : v 0 = 5 := by omega
  have e0 := column_equation q 0
  have cz : carry q 0 = 0 := rfl
  rw [hlow 0 (by omega), v0, cz] at e0
  simp only [Nat.zero_add, Nat.add_zero] at e0
  have eh0 := column_equation q (H - 1)
  have sym0 := ha.2.2.2.1 0 (by omega)
  have ix0 : H - 1 + 1 = H := by omega
  simp only [Nat.sub_zero] at sym0
  rw [hlow (H - 1) (by omega), ix0, hc, ← sym0] at eh0
  simp only [Nat.mul_one] at eh0
  have p0 : q 0 = 15 ∧ carry q 1 = 1 := by omega
  rcases p0 with ⟨q0, c1⟩
  rw [q0] at eh0
  have sum1 : v 1 + v (H - 1) = 9 := by
    simpa only [columnSum, reflected, Nat.add_sub_cancel] using h1
  have sum2 : v 2 + v (H - 2) = 0 := by
    simpa only [columnSum, reflected, Nat.add_sub_cancel] using h2
  have vh1 : v (H - 2) = 0 := by omega
  have e1 := column_equation q 1
  rw [hlow 1 (by omega), c1] at e1
  simp only [Nat.reduceAdd] at e1
  have eh1 := column_equation q (H - 2)
  have sym1 := ha.2.2.2.1 1 (by omega)
  have ix1 : H - 1 - 1 = H - 2 := by omega
  have ix1n : H - 2 + 1 = H - 1 := by omega
  rw [ix1] at sym1
  rw [hlow (H - 2) (by omega), ix1n, ← sym1, vh1] at eh1
  simp only [Nat.zero_add] at eh1
  have hc2 : carry q 2 = 0 ∨ carry q 2 = 1 := by omega
  rcases hc2 with hc2 | hc2 <;> omega

/-- Uniform transfer of the genuine 1/0 source cut across any low
target column. A source-nine pause preserves that cut; every other
allowed emission resets the forward source carry. No choice of an
interior position or reflected bit is part of the conclusion. -/
theorem one_zero_preimage_low_step
    (q p : Nat → Nat) (H i : Nat)
    (ha : Admissible H q) (hng : carry q H = 0) (hi : i < H)
    (hmap : nextColumns q H i = p i)
    (hlow : carry q i = 1) (hback : carry q (H - i) = 0)
    (hsmall : p i ≤ 9) :
    (q i = 9 ∧ p i = 9 ∧ carry q (i + 1) = 1 ∧
      carry q (H - 1 - i) = 0) ∨
    (q i ≤ 4 ∧ carry q (i + 1) = 0 ∧
      p i = 2 * q i + 1 + carry q (H - 1 - i) ∧
      (q i = 4 → carry q (H - 1 - i) = 0)) := by
  have hsym := ha.2.2.2.1 i hi
  have ix : H - 1 - i + 1 = H - i := by omega
  have eh := column_equation q (H - 1 - i)
  rw [ix, hback, ← hsym] at eh
  simp only [Nat.mul_zero, Nat.add_zero] at eh
  have oh := output_bounded q (H - 1 - i)
  have hsource : q i + carry q (H - 1 - i) ≤ 9 := by omega
  have el := column_equation q i
  rw [hlow] at el
  have ep := next_column_no_overflow q H i hi ha.2.2.2.1 hng
  rw [hmap, hlow, hback] at ep
  simp only [Nat.add_zero] at ep
  by_cases hq : q i = 9
  · have hb : carry q (H - 1 - i) = 0 := by omega
    have hn : carry q (i + 1) = 1 := by
      change (q i + carry q i) / 10 = 1
      rw [hq, hlow]
    exact Or.inl ⟨hq, by omega, hn, hb⟩
  · have hq8 : q i ≤ 8 := by omega
    have hn : carry q (i + 1) = 0 := by omega
    have hp : p i = 2 * q i + 1 + carry q (H - 1 - i) := by omega
    exact Or.inr ⟨by omega, hn, hp, by intro hq4; omega⟩

/-- No inverse row is selected: every canonical predecessor of this
target has the nongrowing mode and the displayed complete ports. -/
theorem canonical_six_nine_zero_preimage
    (n N H J : Nat) (u v : Nat → Nat)
    (hu : Canonical n u H) (hv : Canonical N v J)
    (hstep : step n = N) (hJ : 5 ≤ J)
    (h0 : columnSum v J 0 = 6) (h1 : columnSum v J 1 = 9)
    (h2 : columnSum v J 2 = 0) :
    SameIncomingDigits u v H J ∧ H = J ∧
      carry (columnSum u H) H = 0 ∧
      SixNineZeroPorts (columnSum u H) v H := by
  have he := canonical_step_digits n N H J u v hu hv hstep
  have ha := NormalizationBridge.canonical_admissible n u H hu
  rcases he.digits with ⟨hc, hJH, hout⟩ | ⟨hc, hJH, hout⟩
  · subst J
    exact ⟨he, rfl, hc,
      nongrowing_ports (columnSum u H) v H ha hJ hc hout h0 h1 h2⟩
  · subst J
    exact (growing_impossible (columnSum u H) v H ha
      (by omega) hc hout h0 h1 h2).elim

/-- The clock and the predecessor are consequences of the supplied
actual t-10 row. No extra time, room, or incoming-mode premise is used. -/
theorem actual_six_nine_zero_predecessor
    (t J : Nat) (v : Nat → Nat)
    (hv : Canonical (orbit 196 (t - 10)) v J)
    (hJ : 5 ≤ J)
    (h0 : columnSum v J 0 = 6) (h1 : columnSum v J 1 = 9)
    (h2 : columnSum v J 2 = 0) :
    12 ≤ t ∧
      ∃ u : Nat → Nat,
        Canonical (orbit 196 (t - 11)) u J ∧
        step (orbit 196 (t - 11)) = orbit 196 (t - 10) ∧
        SameIncomingDigits u v J J ∧ carry (columnSum u J) J = 0 ∧
        SixNineZeroPorts (columnSum u J) v J := by
  obtain ⟨f, F, hf, _hlower, hupper⟩ := numeric196_width_bounds (t - 10)
  have hFJ := (canonical_unique hf hv).1
  have ht : 12 ≤ t := by omega
  obtain ⟨u, H, hu⟩ := canonical_exists (orbit 196 (t - 11))
    (orbit_positive 196 (by decide) (t - 11))
  have htime : t - 11 + 1 = t - 10 := by omega
  have hstep : step (orbit 196 (t - 11)) = orbit 196 (t - 10) := by
    change orbit 196 (t - 11 + 1) = orbit 196 (t - 10)
    rw [htime]
  obtain ⟨he, hHJ, hng, hports⟩ := canonical_six_nine_zero_preimage
    (orbit 196 (t - 11)) (orbit 196 (t - 10)) H J u v
    hu hv hstep hJ h0 h1 h2
  subst H
  exact ⟨ht, u, hu, hstep, he, hng, hports⟩

#print axioms SixNineZeroPorts
#print axioms one_zero_preimage_low_step
#print axioms canonical_six_nine_zero_preimage
#print axioms actual_six_nine_zero_predecessor

end Direct196Nongrowth.KFourUnitFourZeroThirdAncestryCore
