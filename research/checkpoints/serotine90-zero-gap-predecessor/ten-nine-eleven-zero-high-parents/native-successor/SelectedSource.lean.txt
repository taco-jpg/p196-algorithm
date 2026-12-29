import P196.Direct196Nongrowth.TenZeroNineThirdGrowingBound

/-! SOURCE_ONLY_UNCOMPILED. The two five-column outputs [10,9,11,0,8/9]
force the stated SAME predecessor coefficients and correlated fringe carries.
The canonical endpoint reuses the accepted nongrowth theorem on the supplied
adjacent canonical rows. No predecessor is resampled and no later carry is fixed. -/
namespace P196.Direct196Nongrowth.TenNineElevenZeroHighParents
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

private theorem fringe_carry_equations (q : Nat→Nat) (N i : Nat)
    (hq : Admissible N q) (hi : i<N) :
    carry q (i+1)=(q i+carry q i)/10 ∧
      backCarry q N i=(q i+backCarry q N (i+1))/10 := by
  have hIndex : N-1-i=N-(i+1) := by omega
  simpa only [backCarry,hIndex] using
    folded_carry_transition q N i hi hq.2.2.2.1

private theorem fringe_nongrowing_equation (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hi : i < N) (hNG : carry q N = 0) :
    nextColumns q N i + 10 * (carry q (i + 1) + backCarry q N i) =
      2 * q i + carry q i + backCarry q N (i + 1) := by
  have hIndex : N - 1 - i = N - (i + 1) := by omega
  simpa only [backCarry, hIndex] using
    next_column_no_overflow q N i hi hq.2.2.2.1 hNG

private theorem column_ten_zero_zero (x a b : Nat)
    (hb : b ≤ 1) (hl : a = x / 10) (hr : 0 = (x + b) / 10)
    (he : 10 + 10 * a = 2 * x + b) :
    x = 5 ∧ a = 0 ∧ b = 0 := by omega

private theorem column_nine_zero_zero (x a b : Nat)
    (hb : b ≤ 1) (hl : a = x / 10) (_hr : 0 = (x + b) / 10)
    (he : 9 + 10 * a = 2 * x + b) :
    x = 4 ∧ a = 0 ∧ b = 1 := by omega

private theorem column_eleven_zero_one (x a b : Nat)
    (hb : b ≤ 1) (hl : a = x / 10) (hr : 1 = (x + b) / 10)
    (he : 11 + 10 * (a + 1) = 2 * x + b) :
    x = 15 ∧ a = 1 ∧ b = 1 := by omega

private theorem column_zero_one_one (x a b : Nat)
    (hb : b ≤ 1) (hl : a = (x + 1) / 10) (hr : 1 = (x + b) / 10)
    (he : 10 * (a + 1) = 2 * x + 1 + b) :
    x = 9 ∧ a = 1 ∧ b = 1 := by omega

private theorem column_eight_one_one (x a b : Nat)
    (hb : b ≤ 1) (hl : a = (x + 1) / 10) (hr : 1 = (x + b) / 10)
    (he : 8 + 10 * (a + 1) = 2 * x + 1 + b) :
    x = 13 ∧ a = 1 ∧ b = 1 := by omega

private theorem column_nine_one_one (x a b : Nat)
    (hx : x ≤ 18) (hb : b ≤ 1) (hl : a = (x + 1) / 10) (_hr : 1 = (x + b) / 10)
    (he : 9 + 10 * (a + 1) = 2 * x + 1 + b) :
    x = 14 ∧ a = 1 ∧ b = 0 := by omega

theorem ten_nine_eleven_zero_eight_nine_nongrowing_profile (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (hN : 5 ≤ N) (hNG : carry q N = 0)
    (hWord : nextColumns q N 0 = 10 ∧ nextColumns q N 1 = 9 ∧
      nextColumns q N 2 = 11 ∧ nextColumns q N 3 = 0 ∧
      (nextColumns q N 4 = 8 ∨ nextColumns q N 4 = 9)) :
    q 0 = 5 ∧ q 1 = 4 ∧ q 2 = 15 ∧ q 3 = 9 ∧
      carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q 3 = 1 ∧
      carry q 4 = 1 ∧ carry q 5 = 1 ∧
      backCarry q N 1 = 0 ∧ backCarry q N 2 = 1 ∧
      backCarry q N 3 = 1 ∧ backCarry q N 4 = 1 ∧
      ((nextColumns q N 4 = 8 ∧ q 4 = 13 ∧ backCarry q N 5 = 1) ∨
       (nextColumns q N 4 = 9 ∧ q 4 = 14 ∧ backCarry q N 5 = 0)) := by
  have hIndex (i : Nat) (hi : i < 5) : i < N :=
    Nat.lt_of_lt_of_le hi hN
  have hBit (i : Nat) : backCarry q N i ≤ 1 :=
    carry_bounded q N hq.2.2.1 (N - i) (Nat.sub_le N i)
  have hLow0 : carry q 0 = 0 := rfl
  have hBack0 : backCarry q N 0 = 0 := by
    simpa only [backCarry, Nat.sub_zero] using hNG
  obtain ⟨h0, h1, h2, h3, h4⟩ := hWord
  obtain ⟨hL0, hB0⟩ := fringe_carry_equations q N 0 hq
    (hIndex 0 (by decide))
  have hE0 := fringe_nongrowing_equation q N 0 hq
    (hIndex 0 (by decide)) hNG
  obtain ⟨hQ0, hLow1, hBack1⟩ :=
    column_ten_zero_zero (q 0) (carry q 1) (backCarry q N 1) (hBit 1)
      (by simpa only [hLow0, Nat.add_zero] using hL0)
      (by simpa only [hBack0] using hB0)
      (by simpa only [h0, hLow0, hBack0, Nat.add_zero] using hE0)
  obtain ⟨hL1, hB1⟩ := fringe_carry_equations q N 1 hq
    (hIndex 1 (by decide))
  have hE1 := fringe_nongrowing_equation q N 1 hq
    (hIndex 1 (by decide)) hNG
  obtain ⟨hQ1, hLow2, hBack2⟩ :=
    column_nine_zero_zero (q 1) (carry q 2) (backCarry q N 2) (hBit 2)
      (by simpa only [hLow1, Nat.add_zero] using hL1)
      (by simpa only [hBack1] using hB1)
      (by simpa only [h1, hLow1, hBack1, Nat.add_zero] using hE1)
  obtain ⟨hL2, hB2⟩ := fringe_carry_equations q N 2 hq
    (hIndex 2 (by decide))
  have hE2 := fringe_nongrowing_equation q N 2 hq
    (hIndex 2 (by decide)) hNG
  obtain ⟨hQ2, hLow3, hBack3⟩ :=
    column_eleven_zero_one (q 2) (carry q 3) (backCarry q N 3) (hBit 3)
      (by simpa only [hLow2, Nat.add_zero] using hL2)
      (by simpa only [hBack2] using hB2)
      (by simpa only [h2, hLow2, hBack2, Nat.add_zero] using hE2)
  obtain ⟨hL3, hB3⟩ := fringe_carry_equations q N 3 hq
    (hIndex 3 (by decide))
  have hE3 := fringe_nongrowing_equation q N 3 hq
    (hIndex 3 (by decide)) hNG
  obtain ⟨hQ3, hLow4, hBack4⟩ :=
    column_zero_one_one (q 3) (carry q 4) (backCarry q N 4) (hBit 4)
      (by simpa only [hLow3] using hL3)
      (by simpa only [hBack3] using hB3)
      (by simpa only [h3, hLow3, hBack3, Nat.zero_add] using hE3)
  obtain ⟨hL4, hB4⟩ := fringe_carry_equations q N 4 hq
    (hIndex 4 (by decide))
  have hE4 := fringe_nongrowing_equation q N 4 hq
    (hIndex 4 (by decide)) hNG
  rcases h4 with hEight | hNine
  · obtain ⟨hQ4, hLow5, hBack5⟩ :=
      column_eight_one_one (q 4) (carry q 5) (backCarry q N 5) (hBit 5)
        (by simpa only [hLow4] using hL4)
        (by simpa only [hBack4] using hB4)
        (by simpa only [hEight, hLow4, hBack4] using hE4)
    exact ⟨hQ0, hQ1, hQ2, hQ3, hLow1, hLow2, hLow3, hLow4, hLow5,
      hBack1, hBack2, hBack3, hBack4, Or.inl ⟨hEight, hQ4, hBack5⟩⟩
  · obtain ⟨hQ4, hLow5, hBack5⟩ :=
      column_nine_one_one (q 4) (carry q 5) (backCarry q N 5)
        (hq.2.2.1 4 (hIndex 4 (by decide))) (hBit 5)
        (by simpa only [hLow4] using hL4)
        (by simpa only [hBack4] using hB4)
        (by simpa only [hNine, hLow4, hBack4] using hE4)
    exact ⟨hQ0, hQ1, hQ2, hQ3, hLow1, hLow2, hLow3, hLow4, hLow5,
      hBack1, hBack2, hBack3, hBack4, Or.inr ⟨hNine, hQ4, hBack5⟩⟩

theorem numeric_ten_nine_eleven_zero_eight_nine_parents (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t)
    (p o : Nat → Nat) (P O : Nat)
    (hp : Canonical (orbit n (t - 1)) p P)
    (ho : Canonical (orbit n t) o O) (hO : 5 ≤ O)
    (hWord : columnSum o O 0 = 10 ∧ columnSum o O 1 = 9 ∧
      columnSum o O 2 = 11 ∧ columnSum o O 3 = 0 ∧
      (columnSum o O 4 = 8 ∨ columnSum o O 4 = 9)) :
    5 ≤ P ∧ carry (columnSum p P) P = 0 ∧ P = O ∧
      nextWidth (columnSum p P) P = O ∧
      (∀ i, i < O → nextColumns (columnSum p P) P i = columnSum o O i) ∧
      columnSum p P 0 = 5 ∧ columnSum p P 1 = 4 ∧
      columnSum p P 2 = 15 ∧ columnSum p P 3 = 9 ∧
      carry (columnSum p P) 1 = 0 ∧ carry (columnSum p P) 2 = 0 ∧
      carry (columnSum p P) 3 = 1 ∧ carry (columnSum p P) 4 = 1 ∧
      carry (columnSum p P) 5 = 1 ∧
      backCarry (columnSum p P) P 1 = 0 ∧
      backCarry (columnSum p P) P 2 = 1 ∧
      backCarry (columnSum p P) P 3 = 1 ∧
      backCarry (columnSum p P) P 4 = 1 ∧
      ((columnSum o O 4 = 8 ∧ columnSum p P 4 = 13 ∧
          backCarry (columnSum p P) P 5 = 1) ∨
       (columnSum o O 4 = 9 ∧ columnSum p P 4 = 14 ∧
          backCarry (columnSum p P) P 5 = 0)) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hWord
  obtain ⟨_hO4, _hP4, hNG, hPO, hWidth, hMap⟩ :=
    P196.Direct196Nongrowth.TenZeroNineThirdGrowingBound.numeric_ten_zero_nine_eleven_nongrowing
      n t hn ht p o P O hp ho (by omega) ⟨h0, Or.inr h1, h2⟩
  have hP5 : 5 ≤ P := by
    rw [hPO]
    exact hO
  have hpA : Admissible P (columnSum p P) :=
    NormalizationBridge.canonical_admissible (orbit n (t - 1)) p P hp
  have hIndex (i : Nat) (hi : i < 5) : i < O :=
    Nat.lt_of_lt_of_le hi hO
  have hOut : nextColumns (columnSum p P) P 0 = 10 ∧
      nextColumns (columnSum p P) P 1 = 9 ∧
      nextColumns (columnSum p P) P 2 = 11 ∧
      nextColumns (columnSum p P) P 3 = 0 ∧
      (nextColumns (columnSum p P) P 4 = 8 ∨
       nextColumns (columnSum p P) P 4 = 9) := by
    refine ⟨(hMap 0 (hIndex 0 (by decide))).trans h0,
      (hMap 1 (hIndex 1 (by decide))).trans h1,
      (hMap 2 (hIndex 2 (by decide))).trans h2,
      (hMap 3 (hIndex 3 (by decide))).trans h3, ?_⟩
    rw [hMap 4 (hIndex 4 (by decide))]
    exact h4
  have hProfile := ten_nine_eleven_zero_eight_nine_nongrowing_profile
    (columnSum p P) P hpA hP5 hNG hOut
  rw [hMap 4 (hIndex 4 (by decide))] at hProfile
  exact ⟨hP5, hNG, hPO, hWidth, hMap, hProfile⟩

end P196.Direct196Nongrowth.TenNineElevenZeroHighParents
