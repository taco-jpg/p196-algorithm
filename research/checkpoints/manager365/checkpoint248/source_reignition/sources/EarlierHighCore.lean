import P196.Foundations.LychrelDigitSums

/-!
Uniform coupling of an earlier nongrowing row through the following
growing and two nongrowing edges. The local conclusion is indexed by
an arbitrary valid column, not a fixed-width search.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourUnitFourEarlierHighCore

open Lychrel196 DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false

structure FourStepRows (P W Z Y A : Nat → Nat) (K : Nat) : Prop where
  p_admissible : Admissible K P
  w_admissible : Admissible K W
  z_admissible : Admissible (K + 1) Z
  y_admissible : Admissible (K + 1) Y
  a_admissible : Admissible (K + 1) A
  p_nongrowth : carry P K = 0
  w_growth : carry W K = 1
  z_nongrowth : carry Z (K + 1) = 0
  y_nongrowth : carry Y (K + 1) = 0
  pw_columns : ∀ r, r < K → nextColumns P K r = W r
  wz_columns : ∀ r, r < K + 1 → nextColumns W K r = Z r
  zy_columns : ∀ r, r < K + 1 → nextColumns Z (K + 1) r = Y r
  ya_columns : ∀ r, r < K + 1 → nextColumns Y (K + 1) r = A r

private theorem scalar_window
    (p w z y a bp bz byp cp cw cz cy : Nat)
    (hp : p ≤ 18) (hbp : bp ≤ 1) (hbz : bz ≤ 1) (_hby : byp ≤ 1)
    (hcp : cp ≤ 1) (hcw : cw ≤ 1) (hcy : cy ≤ 1)
    (hw : 9 ≤ w) (hy : 9 ≤ y) (ha : a ≤ 9)
    (hpd : cp = p / 10) (hwd : cw = (w + 1) / 10)
    (hzd : cz = (z + 1) / 10)
    (hpw : w + 10 * (cp + 1) = 2 * p + bp)
    (hwz : z + 10 * cw = w + 1)
    (hzy : y + 10 * cz = 2 * z + 1 + bz)
    (hya : a + 10 * (cy + 1) = 2 * y + byp) :
    16 ≤ p ∧ p ≤ 17 ∧ cp = 1 ∧
    13 ≤ w ∧ w ≤ 15 ∧ 4 ≤ z ∧ z ≤ 6 ∧
    (p = 16 → bp = 1) := by
  have hcw1 : cw = 1 := by omega
  have hcp1 : cp = 1 := by
    by_cases hcp0 : cp = 0
    · have hp9 : p ≤ 9 := by omega
      have hw9 : w = 9 := by omega
      have hz0 : z = 0 := by omega
      have hcz0 : cz = 0 := by omega
      omega
    · omega
  have hw17 : w ≤ 17 := by omega
  have hz8 : z ≤ 8 := by omega
  have hcz0 : cz = 0 := by omega
  have hy14 : y ≤ 14 := by omega
  have hz4 : 4 ≤ z := by omega
  have hz6 : z ≤ 6 := by omega
  refine ⟨by omega, by omega, hcp1, by omega, by omega, hz4, hz6, ?_⟩
  intro hp16
  omega

/-- At every valid column carrying the retained nine-branch cuts,
the earlier coefficient is16 or17 and is not a true central column.
All four full joins and the actual reflected carries are explicit. -/
theorem nine_cut_forces_high
    (P W Z Y A : Nat → Nat) (K i : Nat)
    (hR : FourStepRows P W Z Y A K)
    (hi0 : 0 < i) (hi : i < K)
    (hPlow : carry P i = 0) (hPback : carry P (K - i) = 1)
    (hWprev : W (i - 1) = 9)
    (hWlow : carry W i = 1) (hWback : carry W (K - i) = 1)
    (hZlow : carry Z i = 1) (hZback : carry Z (K + 1 - i) = 0)
    (hYlow : carry Y i = 0) (hYback : carry Y (K + 1 - i) = 1)
    (hAback : carry A (K + 1 - i) = 0) :
    16 ≤ P i ∧ P i ≤ 17 ∧ carry P (i + 1) = 1 ∧
    13 ≤ W i ∧ W i ≤ 15 ∧ 4 ≤ Z i ∧ Z i ≤ 6 ∧
    (P i = 16 → carry P (K - 1 - i) = 1) ∧
    i ≠ K - 1 - i := by
  have cp := carry_bounded P K hR.p_admissible.2.2.1
  have cw := carry_bounded W K hR.w_admissible.2.2.1
  have cz := carry_bounded Z (K + 1) hR.z_admissible.2.2.1
  have cy := carry_bounded Y (K + 1) hR.y_admissible.2.2.1
  have tp := folded_carry_transition P K i hi hR.p_admissible.2.2.2.1
  have tw := folded_carry_transition W K i hi hR.w_admissible.2.2.2.1
  have tz := folded_carry_transition Z (K + 1) i (by omega)
    hR.z_admissible.2.2.2.1
  have ty := folded_carry_transition Y (K + 1) i (by omega)
    hR.y_admissible.2.2.2.1
  have ta := folded_carry_transition A (K + 1) i (by omega)
    hR.a_admissible.2.2.2.1
  have hpd : carry P (i + 1) = P i / 10 := by
    simpa only [hPlow, Nat.add_zero] using tp.1
  have hwd : carry W (i + 1) = (W i + 1) / 10 := by
    simpa only [hWlow] using tw.1
  have hzd : carry Z (i + 1) = (Z i + 1) / 10 := by
    simpa only [hZlow] using tz.1
  have hw9 : 9 ≤ W i := by
    have hb := tw.2
    rw [hWback] at hb
    have hbit := cw (K - 1 - i) (by omega)
    omega
  have hy9 : 9 ≤ Y i := by
    have hb := ty.2
    rw [hYback] at hb
    have hbit := cy (K + 1 - 1 - i) (by omega)
    omega
  have ha9 : A i ≤ 9 := by
    have hb := ta.2
    rw [hAback] at hb
    omega
  have twprev := (folded_carry_transition W K (i - 1) (by omega)
    hR.w_admissible.2.2.2.1).2
  have ix0 : K - (i - 1) = K - i + 1 := by omega
  have ix1 : K - 1 - (i - 1) = K - i := by omega
  have hwprevback : carry W (K - i + 1) = 1 := by
    simpa only [ix0, ix1, hWprev, hWback, Nat.reduceAdd, Nat.reduceDiv] using twprev
  have pw := next_column_no_overflow P K i hi hR.p_admissible.2.2.2.1
    hR.p_nongrowth
  rw [hR.pw_columns i hi, hPlow, hPback] at pw
  simp only [Nat.add_zero] at pw
  have wz := next_column_overflow_interior W K i hi0 hi
    hR.w_admissible.2.2.2.1 hR.w_growth
  rw [hR.wz_columns i (by omega), hWprev, hWlow, hWback, hwprevback] at wz
  have wz' : Z i + 10 * carry W (i + 1) = W i + 1 := by omega
  have zy := next_column_no_overflow Z (K + 1) i (by omega)
    hR.z_admissible.2.2.2.1 hR.z_nongrowth
  rw [hR.zy_columns i (by omega), hZlow, hZback] at zy
  simp only [Nat.add_zero, Nat.add_sub_cancel] at zy
  have ya := next_column_no_overflow Y (K + 1) i (by omega)
    hR.y_admissible.2.2.2.1 hR.y_nongrowth
  rw [hR.ya_columns i (by omega), hYlow, hYback] at ya
  simp only [Nat.add_zero, Nat.add_sub_cancel] at ya
  have hs := scalar_window (P i) (W i) (Z i) (Y i) (A i)
    (carry P (K - 1 - i)) (carry Z (K - i)) (carry Y (K - i))
    (carry P (i + 1)) (carry W (i + 1)) (carry Z (i + 1)) (carry Y (i + 1))
    (hR.p_admissible.2.2.1 i hi)
    (cp (K - 1 - i) (by omega)) (cz (K - i) (by omega))
    (cy (K - i) (by omega))
    (cp (i + 1) (by omega)) (cw (i + 1) (by omega))
    (cy (i + 1) (by omega)) hw9 hy9 ha9 hpd hwd hzd pw wz' zy ya
  rcases hs with ⟨hp16, hp17, hpnext, hw13, hw15, hz4, hz6, hpbit⟩
  refine ⟨hp16, hp17, hpnext, hw13, hw15, hz4, hz6, hpbit, ?_⟩
  intro hcentre
  have hpCases : P i = 16 ∨ P i = 17 := by omega
  rcases hpCases with hp | hp
  · have hb := hpbit hp
    rw [← hcentre, hPlow] at hb
    omega
  · have hpar := hR.p_admissible.2.2.2.2 i hi hcentre
    rw [hp] at hpar
    omega

/-- A zero reflected cut makes its own coefficient low. Any already
supplied high at or beyond that index must therefore occur strictly
later. The same high witness and its exact left-half/centre condition
are retained; no least-high assumption is used. -/
theorem high_after_zero_cut
    (P : Nat → Nat) (K a : Nat)
    (hA : Admissible K P) (ha : a < K)
    (hBack : carry P (K - a) = 0)
    (hHigh : ∃ i, a ≤ i ∧ i < K ∧ 2 * i < K ∧ 10 ≤ P i) :
    ∃ i, a + 1 ≤ i ∧ i < K ∧ 2 * i < K ∧ 10 ≤ P i := by
  have hcell := (folded_carry_transition P K a ha hA.2.2.2.1).2
  rw [hBack] at hcell
  have hlow : P a ≤ 9 := by omega
  obtain ⟨i, hai, hi, hleft, hlarge⟩ := hHigh
  have hne : i ≠ a := by
    intro heq
    rw [heq] at hlarge
    omega
  exact ⟨i, by omega, hi, hleft, hlarge⟩


/-- A derived first high coefficient, with its complete nongrowing
emission. The index is separate from any downstream departure index.
The half bound deliberately permits the true odd-width central column. -/
structure FirstHighCut (P : Nat → Nat) (K a m : Nat) : Prop where
  start : a ≤ m
  valid : m < K
  half : 2 * m < K
  large : 10 ≤ P m
  before : ∀ r, r < m → P r ≤ 9
  low_carries : ∀ r, r ≤ m → carry P r = 0
  next_low : carry P (m + 1) = 1
  reflected : carry P (K - m) = 1
  reflected_bit : carry P (K - 1 - m) ≤ 1
  low_digit : output P m = P m - 10
  high_digit : output P (K - 1 - m) = P m - 10 + carry P (K - 1 - m)
  pair : nextColumns P K m = 2 * (P m - 10) + carry P (K - 1 - m)
  pair_bound : nextColumns P K m ≤ 17
  previous : 0 < m →
    (P (m - 1) ≤ 8 ∧ carry P (K - m + 1) = 0 ∧
      nextColumns P K (m - 1) = 2 * P (m - 1) + 1) ∨
    (P (m - 1) = 9 ∧ carry P (K - m + 1) = 1 ∧
      nextColumns P K (m - 1) = 9)
  centre : m = K - 1 - m →
    P m % 2 = 0 ∧ carry P (K - 1 - m) = 0 ∧
      nextColumns P K m = 2 * (P m - 10)

private theorem bounded_first_high (P : Nat → Nat) (n : Nat) :
    (∀ r, r ≤ n → P r ≤ 9) ∨
    (∃ m, m ≤ n ∧ 10 ≤ P m ∧ ∀ r, r < m → P r ≤ 9) := by
  induction n with
  | zero =>
      by_cases h0 : P 0 ≤ 9
      · refine Or.inl ?_
        intro r hr
        have hr0 : r = 0 := by omega
        simpa only [hr0] using h0
      · exact Or.inr ⟨0, by omega, by omega, by intro r hr; omega⟩
  | succ n ih =>
      rcases ih with hlow | hfirst
      · by_cases hn : P (n + 1) ≤ 9
        · refine Or.inl ?_
          intro r hr
          by_cases hrn : r ≤ n
          · exact hlow r hrn
          · have heq : r = n + 1 := by omega
            simpa only [heq] using hn
        · exact Or.inr ⟨n + 1, by omega, by omega, by
            intro r hr
            exact hlow r (by omega)⟩
      · obtain ⟨m, hm, hlarge, hbefore⟩ := hfirst
        exact Or.inr ⟨m, by omega, hlarge, hbefore⟩

private theorem prefix_low_carries (P : Nat → Nat) (m : Nat)
    (hSmall : ∀ r, r < m → P r ≤ 9) :
    ∀ r, r ≤ m → carry P r = 0 := by
  intro r
  induction r with
  | zero =>
      intro _hr
      rfl
  | succ r ih =>
      intro hr
      have hprev := ih (by omega)
      have hcell := hSmall r (by omega)
      change (P r + carry P r) / 10 = 0
      rw [hprev]
      omega

/-- A finite minimum is derived from the supplied high witness.
No least-high, room, downstream-order, or reflected-bit premise is added.
The emitted low/high digits and pair retain the actual reflected bit. -/
theorem first_high_emission
    (P : Nat → Nat) (K a : Nat)
    (hA : Admissible K P) (hNG : carry P K = 0)
    (hFront : ∀ r, r < a → P r ≤ 9)
    (hHigh : ∃ i, a ≤ i ∧ i < K ∧ 2 * i < K ∧ 10 ≤ P i) :
    ∃ m, FirstHighCut P K a m := by
  obtain ⟨i, _hai, hi, hhalf, hlarge⟩ := hHigh
  have hScan := bounded_first_high P i
  rcases hScan with hAll | hFirst
  · have hl := hAll i (by omega)
    omega
  · obtain ⟨m, hmi, hmLarge, hBefore⟩ := hFirst
    have ham : a ≤ m := by
      by_cases hma : m < a
      · have hs := hFront m hma
        omega
      · omega
    have hm : m < K := by omega
    have hmHalf : 2 * m < K := by omega
    have hLow := prefix_low_carries P m hBefore
    have hc0 : carry P m = 0 := hLow m (by omega)
    have hPbound : P m ≤ 18 := hA.2.2.1 m hm
    have hBits := carry_bounded P K hA.2.2.1
    have hb : carry P (K - 1 - m) ≤ 1 := hBits (K - 1 - m) (by omega)
    have ht := folded_carry_transition P K m hm hA.2.2.2.1
    have hNext : carry P (m + 1) = 1 := by
      have hl := ht.1
      rw [hc0] at hl
      omega
    have hBack : carry P (K - m) = 1 := by
      have hh := ht.2
      omega
    have hlo := column_equation P m
    rw [hc0, hNext] at hlo
    have hLowDigit : output P m = P m - 10 := by omega
    have hhi := column_equation P (K - 1 - m)
    have hind : K - 1 - m + 1 = K - m := by omega
    rw [hind, hBack, ← hA.2.2.2.1 m hm] at hhi
    have hHighDigit : output P (K - 1 - m) =
        P m - 10 + carry P (K - 1 - m) := by omega
    have hp := next_column_no_overflow P K m hm hA.2.2.2.1 hNG
    rw [hNext, hBack, hc0] at hp
    have hPair : nextColumns P K m =
        2 * (P m - 10) + carry P (K - 1 - m) := by omega
    have hPairBound : nextColumns P K m ≤ 17 := by omega
    have hPrevious : 0 < m →
        (P (m - 1) ≤ 8 ∧ carry P (K - m + 1) = 0 ∧
          nextColumns P K (m - 1) = 2 * P (m - 1) + 1) ∨
        (P (m - 1) = 9 ∧ carry P (K - m + 1) = 1 ∧
          nextColumns P K (m - 1) = 9) := by
      intro hm0
      have hp := hBefore (m - 1) (by omega)
      have hl := hLow (m - 1) (by omega)
      have hps : m - 1 + 1 = m := by omega
      have hib : K - (m - 1) = K - m + 1 := by omega
      have hin : K - 1 - (m - 1) = K - m := by omega
      have htPrev := (folded_carry_transition P K (m - 1) (by omega)
        hA.2.2.2.1).2
      rw [hib, hin, hBack] at htPrev
      have he := next_column_no_overflow P K (m - 1) (by omega)
        hA.2.2.2.1 hNG
      rw [hps, hib, hin, hc0, hBack, hl] at he
      simp only [Nat.zero_add, Nat.add_zero] at he
      by_cases h9 : P (m - 1) = 9
      · have hb1 : carry P (K - m + 1) = 1 := by omega
        exact Or.inr ⟨h9, hb1, by omega⟩
      · have hb0 : carry P (K - m + 1) = 0 := by omega
        exact Or.inl ⟨by omega, hb0, by omega⟩
    have hCentre : m = K - 1 - m →
        P m % 2 = 0 ∧ carry P (K - 1 - m) = 0 ∧
          nextColumns P K m = 2 * (P m - 10) := by
      intro hc
      have hEven := hA.2.2.2.2 m hm hc
      have hBitZero : carry P (K - 1 - m) = 0 := by
        simpa only [← hc] using hc0
      exact ⟨hEven, hBitZero, by omega⟩
    exact ⟨m, {
      start := ham
      valid := hm
      half := hmHalf
      large := hmLarge
      before := hBefore
      low_carries := hLow
      next_low := hNext
      reflected := hBack
      reflected_bit := hb
      low_digit := hLowDigit
      high_digit := hHighDigit
      pair := hPair
      pair_bound := hPairBound
      previous := hPrevious
      centre := hCentre
    }⟩

#print axioms nine_cut_forces_high
#print axioms high_after_zero_cut
#print axioms first_high_emission

end Direct196Nongrowth.KFourUnitFourEarlierHighCore
