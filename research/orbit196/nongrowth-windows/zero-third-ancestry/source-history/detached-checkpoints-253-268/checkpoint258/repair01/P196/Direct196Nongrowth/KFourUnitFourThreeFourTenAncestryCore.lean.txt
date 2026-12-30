import P196.Foundations.LychrelDigitSums

/-!
A two-step image restriction for the paired prefix3/4/10.
All rows use their actual widths, low carries and reflected carries.
The final width supplies the necessary interior room; no orbit clock
or inverse orientation is a caller assumption in this generic core.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourUnitFourThreeFourTenAncestryCore

open DecimalDigits FoldedDecimal DecimalZeroGap

set_option autoImplicit false
set_option Elab.async false

private theorem physical_step
    (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hi : i < N) :
    carry q i ≤ 1 ∧ carry q (i + 1) ≤ 1 ∧
    backCarry q N i ≤ 1 ∧ backCarry q N (i + 1) ≤ 1 ∧
    carry q (i + 1) = (q i + carry q i) / 10 ∧
    backCarry q N i = (q i + backCarry q N (i + 1)) / 10 := by
  have cb := carry_bounded q N hq.2.2.1
  have ht := folded_carry_transition q N i hi hq.2.2.2.1
  have ix : N - 1 - i = N - (i + 1) := by omega
  refine ⟨cb i (by omega), cb (i + 1) (by omega),
    cb (N - i) (by omega), cb (N - (i + 1)) (by omega), ht.1, ?_⟩
  simpa only [backCarry, ix] using ht.2

private theorem nongrowing_balance
    (q p : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hng : carry q N = 0)
    (hMap : ∀ s, s < N → nextColumns q N s = p s)
    (hi : i < N) :
    p i + 10 * (carry q (i + 1) + backCarry q N i) =
      2 * q i + carry q i + backCarry q N (i + 1) := by
  have h := next_column_no_overflow q N i hi hq.2.2.2.1 hng
  rw [hMap i hi] at h
  have ix : N - 1 - i = N - (i + 1) := by omega
  simpa only [backCarry, ix] using h

private theorem growing_balance
    (q z : Nat → Nat) (K i : Nat)
    (hq : Admissible K q) (hg : carry q K = 1)
    (hMap : ∀ s, s < K + 1 → nextColumns q K s = z s)
    (hi0 : 0 < i) (hi : i < K) :
    z i + 10 * (carry q (i + 1) + backCarry q K (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q K i := by
  have h := next_column_overflow_interior q K i hi0 hi hq.2.2.2.1 hg
  rw [hMap i (by omega)] at h
  have ix : K - (i - 1) = K - i + 1 := by omega
  simpa only [backCarry, ix] using h


/-- For every admissible source width, an image with outer paired
coefficient1 has second paired coefficient at most10. The one-column
growing source is handled explicitly. -/
theorem image_outer_one_second_le_ten
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q)
    (h0 : nextColumns q N 0 = 1) :
    nextColumns q N 1 ≤ 10 := by
  have hN : 0 < N := hq.1
  have hPositive : 0 < q 0 := hq.2.1
  have hCarryBound : carry q N ≤ 1 :=
    carry_bounded q N hq.2.2.1 N (by omega)
  have hModes : carry q N = 0 ∨ carry q N = 1 := by omega
  rcases hModes with hNG | hGrow
  · have hL0 : carry q 0 = 0 := rfl
    have hB0 : backCarry q N 0 = 0 := by
      simpa only [backCarry, Nat.sub_zero] using hNG
    rcases physical_step q N 0 hq hN with
      ⟨_hl0, _hl1, _hb0, hB1Bound, hL0eq, hB0eq⟩
    change carry q 1 = (q 0 + carry q 0) / 10 at hL0eq
    change backCarry q N 0 = (q 0 + backCarry q N 1) / 10 at hB0eq
    have hBalance := nongrowing_balance q (nextColumns q N) N 0
      hq hNG (by intro i _hi; rfl) hN
    change nextColumns q N 0 + 10 * (carry q 1 + backCarry q N 0) =
      2 * q 0 + carry q 0 + backCarry q N 1 at hBalance
    have hL1 : carry q 1 = 0 := by omega
    omega
  · have hOuter := next_column_overflow_outer q N hN hGrow
    have hL1Bound : carry q 1 ≤ 1 :=
      carry_bounded q N hq.2.2.1 1 (by omega)
    have hQ0 : q 0 = 10 := by omega
    have hL1 : carry q 1 = 1 := by omega
    by_cases hN1 : N = 1
    · have hWidth : nextWidth q N = 2 := by
        simp only [nextWidth, hN1, hL1, Nat.one_ne_zero, if_false,
          Nat.reduceAdd]
      have ha := NormalizationBridge.admissible_next q N hq
      have hs := ha.2.2.2.1 0 ha.1
      have hPair : nextColumns q N 0 = nextColumns q N 1 := by
        simpa only [hWidth, Nat.reduceSub, Nat.sub_zero] using hs
      omega
    · have hN2 : 2 ≤ N := by omega
      have hB0 : backCarry q N 0 = 1 := by
        simpa only [backCarry, Nat.sub_zero] using hGrow
      rcases physical_step q N 1 hq (by omega) with
        ⟨_hl1, _hl2, hB1Bound, _hb2, hL1eq, _hB1eq⟩
      change carry q 2 = (q 1 + carry q 1) / 10 at hL1eq
      rw [hL1] at hL1eq
      have hBalance := growing_balance q (nextColumns q N) N 1
        hq hGrow (by intro i _hi; rfl) (by decide) (by omega)
      change nextColumns q N 1 + 10 * (carry q 2 + backCarry q N 0) =
        q 1 + q 0 + carry q 1 + backCarry q N 1 at hBalance
      have hDiv := Nat.mod_add_div (q 1 + 1) 10
      have hMod := Nat.mod_lt (q 1 + 1) (by decide : 0 < 10)
      rw [← hL1eq] at hDiv
      omega

#print axioms image_outer_one_second_le_ten

private theorem nongrowing_three_four_source
    (q s : Nat → Nat) (H : Nat)
    (hq : Admissible H q) (hH : 2 ≤ H) (hNG : carry q H = 0)
    (hMap : ∀ i, i < H → nextColumns q H i = s i)
    (h0 : s 0 = 3) (h1 : s 1 = 4) :
    q 0 = 1 ∧ q 1 = 12 := by
  have hL0 : carry q 0 = 0 := rfl
  have hB0 : backCarry q H 0 = 0 := by
    simpa only [backCarry, Nat.sub_zero] using hNG
  rcases physical_step q H 0 hq (by omega) with
    ⟨_hl0, _hl1, _hb0, hB1Bound, hL0eq, hB0eq⟩
  change backCarry q H 1 ≤ 1 at hB1Bound
  change carry q 1 = (q 0 + carry q 0) / 10 at hL0eq
  change backCarry q H 0 = (q 0 + backCarry q H 1) / 10 at hB0eq
  have hE0 := nongrowing_balance q s H 0 hq hNG hMap (by omega)
  change s 0 + 10 * (carry q 1 + backCarry q H 0) =
    2 * q 0 + carry q 0 + backCarry q H 1 at hE0
  have hL1 : carry q 1 = 0 := by omega
  have hQ0 : q 0 = 1 := by omega
  have hB1 : backCarry q H 1 = 1 := by omega
  rcases physical_step q H 1 hq (by omega) with
    ⟨_hl1, hL2Bound, _hb1, hB2Bound, hL1eq, hB1eq⟩
  change carry q 2 ≤ 1 at hL2Bound
  change backCarry q H 2 ≤ 1 at hB2Bound
  change carry q 2 = (q 1 + carry q 1) / 10 at hL1eq
  change backCarry q H 1 = (q 1 + backCarry q H 2) / 10 at hB1eq
  have hE1 := nongrowing_balance q s H 1 hq hNG hMap (by omega)
  change s 1 + 10 * (carry q 2 + backCarry q H 1) =
    2 * q 1 + carry q 1 + backCarry q H 2 at hE1
  have hL2 : carry q 2 = 1 := by
    have hCases : carry q 2 = 0 ∨ carry q 2 = 1 := by omega
    rcases hCases with hZero | hOne
    · omega
    · exact hOne
  exact ⟨hQ0, by omega⟩

/-- The three genuine growing prefixes are12/1/9,12/1/18,12/10/18.
No reflected carry at1 is selected. The exact column3 equation retains
both outgoing carry values and proves the common lower bound. -/
private theorem growing_three_four_ten_source
    (q s : Nat → Nat) (H : Nat)
    (hq : Admissible H q) (hH : 4 ≤ H) (hGrow : carry q H = 1)
    (hMap : ∀ i, i < H + 1 → nextColumns q H i = s i)
    (h0 : s 0 = 3) (h1 : s 1 = 4) (h2 : s 2 = 10) :
    q 0 = 12 ∧
      ((q 1 = 1 ∧ q 2 = 9 ∧ carry q 2 = 0 ∧ carry q 3 = 0 ∧
          backCarry q H 1 = 0 ∧ backCarry q H 2 = 0 ∧
          backCarry q H 3 = 0) ∨
       (q 1 = 1 ∧ q 2 = 18 ∧ carry q 2 = 0 ∧ carry q 3 = 1 ∧
          backCarry q H 1 = 0 ∧ backCarry q H 2 = 1) ∨
       (q 1 = 10 ∧ q 2 = 18 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
          backCarry q H 1 = 1 ∧ backCarry q H 2 = 1)) ∧
      8 ≤ s 3 := by
  have hL0 : carry q 0 = 0 := rfl
  have hB0 : backCarry q H 0 = 1 := by
    simpa only [backCarry, Nat.sub_zero] using hGrow
  rcases physical_step q H 0 hq (by omega) with
    ⟨_hl0, hL1Bound, _hb0, hB1Bound, hL0eq, hB0eq⟩
  change carry q 1 ≤ 1 at hL1Bound
  change backCarry q H 1 ≤ 1 at hB1Bound
  change carry q 1 = (q 0 + carry q 0) / 10 at hL0eq
  change backCarry q H 0 = (q 0 + backCarry q H 1) / 10 at hB0eq
  have hE0 := next_column_overflow_outer q H hq.1 hGrow
  rw [hMap 0 (by omega)] at hE0
  have hQ0 : q 0 = 12 := by omega
  have hL1 : carry q 1 = 1 := by omega
  rcases physical_step q H 1 hq (by omega) with
    ⟨_hl1, hL2Bound, _hb1, hB2Bound, hL1eq, hB1eq⟩
  change carry q 2 ≤ 1 at hL2Bound
  change backCarry q H 2 ≤ 1 at hB2Bound
  change carry q 2 = (q 1 + carry q 1) / 10 at hL1eq
  change backCarry q H 1 = (q 1 + backCarry q H 2) / 10 at hB1eq
  have hE1 := growing_balance q s H 1 hq hGrow hMap (by decide) (by omega)
  change s 1 + 10 * (carry q 2 + backCarry q H 0) =
    q 1 + q 0 + carry q 1 + backCarry q H 1 at hE1
  have hSecond :
      (q 1 = 1 ∧ carry q 2 = 0 ∧ backCarry q H 1 = 0) ∨
      (q 1 = 10 ∧ carry q 2 = 1 ∧ backCarry q H 1 = 1) := by
    have hCases : carry q 2 = 0 ∨ carry q 2 = 1 := by omega
    rcases hCases with hZero | hOne
    · exact Or.inl ⟨by omega, hZero, by omega⟩
    · exact Or.inr ⟨by omega, hOne, by omega⟩
  rcases physical_step q H 2 hq (by omega) with
    ⟨_hl2, hL3Bound, _hb2, hB3Bound, hL2eq, hB2eq⟩
  change carry q 3 ≤ 1 at hL3Bound
  change backCarry q H 3 ≤ 1 at hB3Bound
  change carry q 3 = (q 2 + carry q 2) / 10 at hL2eq
  change backCarry q H 2 = (q 2 + backCarry q H 3) / 10 at hB2eq
  have hQ2Bound : q 2 ≤ 18 := hq.2.2.1 2 (by omega)
  have hE2 := growing_balance q s H 2 hq hGrow hMap (by decide) (by omega)
  change s 2 + 10 * (carry q 3 + backCarry q H 1) =
    q 2 + q 1 + carry q 2 + backCarry q H 2 at hE2

  have hPrefixes :
      (q 1 = 1 ∧ q 2 = 9 ∧ carry q 2 = 0 ∧ carry q 3 = 0 ∧
        backCarry q H 1 = 0 ∧ backCarry q H 2 = 0 ∧ backCarry q H 3 = 0) ∨
      (q 1 = 1 ∧ q 2 = 18 ∧ carry q 2 = 0 ∧ carry q 3 = 1 ∧
        backCarry q H 1 = 0 ∧ backCarry q H 2 = 1) ∨
      (q 1 = 10 ∧ q 2 = 18 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
        backCarry q H 1 = 1 ∧ backCarry q H 2 = 1) := by
    have hCases : carry q 3 = 0 ∨ carry q 3 = 1 := by omega
    rcases hSecond with hSmall | hLarge
    · rcases hSmall with ⟨hQ1, hL2, hB1⟩
      rcases hCases with hZero | hOne
      · have hQ2 : q 2 = 9 := by omega
        have hB2 : backCarry q H 2 = 0 := by omega
        have hB3 : backCarry q H 3 = 0 := by omega
        exact Or.inl ⟨hQ1, hQ2, hL2, hZero, hB1, hB2, hB3⟩
      · have hQ2 : q 2 = 18 := by omega
        have hB2 : backCarry q H 2 = 1 := by omega
        exact Or.inr (Or.inl ⟨hQ1, hQ2, hL2, hOne, hB1, hB2⟩)
    · rcases hLarge with ⟨hQ1, hL2, hB1⟩
      rcases hCases with hZero | hOne
      · omega
      · have hQ2 : q 2 = 18 := by omega
        have hB2 : backCarry q H 2 = 1 := by omega
        exact Or.inr (Or.inr ⟨hQ1, hQ2, hL2, hOne, hB1, hB2⟩)
  have hThird :
      (q 2 = 9 ∧ carry q 3 = 0 ∧ backCarry q H 2 = 0 ∧
        backCarry q H 3 = 0) ∨
      (q 2 = 18 ∧ carry q 3 = 1 ∧ backCarry q H 2 = 1) := by
    rcases hPrefixes with hNine | hEighteen | hTen
    · rcases hNine with ⟨_hQ1, hQ2, _hL2, hL3, _hB1, hB2, hB3⟩
      exact Or.inl ⟨hQ2, hL3, hB2, hB3⟩
    · rcases hEighteen with ⟨_hQ1, hQ2, _hL2, hL3, _hB1, hB2⟩
      exact Or.inr ⟨hQ2, hL3, hB2⟩
    · rcases hTen with ⟨_hQ1, hQ2, _hL2, hL3, _hB1, hB2⟩
      exact Or.inr ⟨hQ2, hL3, hB2⟩
  rcases physical_step q H 3 hq (by omega) with
    ⟨_hl3, hL4Bound, _hb3, _hB4Bound, hL3eq, hB3eq⟩
  change carry q 4 ≤ 1 at hL4Bound
  change carry q 4 = (q 3 + carry q 3) / 10 at hL3eq
  change backCarry q H 3 = (q 3 + backCarry q H 4) / 10 at hB3eq
  have hE3 := growing_balance q s H 3 hq hGrow hMap (by decide) (by omega)
  change s 3 + 10 * (carry q 4 + backCarry q H 2) =
    q 3 + q 2 + carry q 3 + backCarry q H 3 at hE3
  have hLower : 8 ≤ s 3 := by
    rcases hThird with hNine | hEighteen
    · rcases hNine with ⟨hQ2, hL3, hB2, hB3⟩
      have hL4 : carry q 4 = 0 := by omega
      omega
    · rcases hEighteen with ⟨hQ2, hL3, hB2⟩
      have hCases : carry q 4 = 0 ∨ carry q 4 = 1 := by omega
      rcases hCases with hZero | hOne
      · omega
      · omega
  exact ⟨hQ0, hPrefixes, hLower⟩

/-- Two genuine image edges exclude the nongrowing1/12 predecessor.
The growing arm retains all three correlated prefixes, with a common
fourth-coefficient lower bound. Only actual row and width maps appear. -/
theorem two_step_three_four_ten_source_lower
    (q r s : Nat → Nat) (N H J : Nat)
    (hq : Admissible N q)
    (hH : nextWidth q N = H)
    (hQR : ∀ i, i < H → nextColumns q N i = r i)
    (hJ : nextWidth r H = J)
    (hRS : ∀ i, i < J → nextColumns r H i = s i)
    (hJ5 : 5 ≤ J)
    (h0 : s 0 = 3) (h1 : s 1 = 4) (h2 : s 2 = 10) :
    carry r H = 1 ∧ 8 ≤ s 3 := by
  have hComputed := NormalizationBridge.admissible_next q N hq
  rw [hH] at hComputed
  have hr : Admissible H r :=
    NormalizationBridge.admissible_congr H (nextColumns q N) r hComputed hQR
  have hCarryBound : carry r H ≤ 1 :=
    carry_bounded r H hr.2.2.1 H (by omega)
  have hModes : carry r H = 0 ∨ carry r H = 1 := by omega
  rcases hModes with hNG | hGrow
  · have hJH : J = H := by
      simpa only [nextWidth, hNG, if_true] using hJ.symm
    have hMap : ∀ i, i < H → nextColumns r H i = s i := by
      intro i hi
      exact hRS i (by omega)
    have hPrefix := nongrowing_three_four_source r s H hr (by omega)
      hNG hMap h0 h1
    have hImage0 : nextColumns q N 0 = 1 :=
      (hQR 0 (by omega)).trans hPrefix.1
    have hImageBound := image_outer_one_second_le_ten q N hq hImage0
    have hImage1 := hQR 1 (by omega)
    have hTwelve := hPrefix.2
    omega
  · have hJH : J = H + 1 := by
      simpa only [nextWidth, hGrow, Nat.one_ne_zero, if_false] using hJ.symm
    have hMap : ∀ i, i < H + 1 → nextColumns r H i = s i := by
      intro i hi
      exact hRS i (by omega)
    have hPrefix := growing_three_four_ten_source r s H hr (by omega)
      hGrow hMap h0 h1 h2
    exact ⟨hGrow, hPrefix.2.2⟩

#print axioms two_step_three_four_ten_source_lower

end Direct196Nongrowth.KFourUnitFourThreeFourTenAncestryCore
