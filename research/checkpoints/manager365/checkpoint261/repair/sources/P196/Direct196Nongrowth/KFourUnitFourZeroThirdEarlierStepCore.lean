import P196.Direct196Nongrowth.KFourUnitFourZeroThirdSourceNineCore

/-!
One additional genuine earlier edge for the fixed source-nine prefix.
The result is necessary ancestry: two nongrowing predecessors followed
by the already-proved growing predecessor. No local prefix is asserted
to be globally realizable or to occur in the 196 orbit.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourUnitFourZeroThirdEarlierStepCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourThreeFourTenAncestryCore

set_option autoImplicit false
set_option Elab.async false

/- These three adapters only transport the existing Foundation carry
and balance equations to backCarry notation; no normalization theorem
or finite closure is reproved. -/
private theorem cell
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

private theorem no_grow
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

private theorem grows
    (q p : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hg : carry q N = 1)
    (hMap : ∀ s, s < N + 1 → nextColumns q N s = p s)
    (hi0 : 0 < i) (hi : i < N) :
    p i + 10 * (carry q (i + 1) + backCarry q N (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q N i := by
  have h := next_column_overflow_interior q N i hi0 hi hq.2.2.2.1 hg
  rw [hMap i (by omega)] at h
  have ix : N - (i - 1) = N - i + 1 := by omega
  simpa only [backCarry, ix] using h

/- Only the prefix information required by the new earlier edge is
exposed. The r1=1 arm is kept without imposing an unnecessary r2 value. -/
private theorem last_growing_prefix
    (r S : Nat → Nat) (H : Nat)
    (hr : Admissible H r) (hH : 4 ≤ H)
    (hg : carry r H = 1)
    (hRS : ∀ i, i < H + 1 → nextColumns r H i = S i)
    (h0 : S 0 = 3) (h1 : S 1 = 4)
    (h2 : S 2 = 10) (h3 : S 3 = 9) :
    r 0 = 12 ∧
      (r 1 = 1 ∨ (r 1 = 10 ∧ r 2 = 18 ∧ (r 3 = 0 ∨ r 3 = 9))) := by
  have c0 : carry r 0 = 0 := rfl
  have b0 : backCarry r H 0 = 1 := by
    exact hg
  rcases cell r H 0 hr (by omega) with
    ⟨_c0b, c1b, _b0b, b1b, ec0, eb0⟩
  change carry r 1 ≤ 1 at c1b
  change backCarry r H 1 ≤ 1 at b1b
  change carry r 1 = (r 0 + carry r 0) / 10 at ec0
  change backCarry r H 0 = (r 0 + backCarry r H 1) / 10 at eb0
  have e0 := next_column_overflow_outer r H hr.1 hg
  rw [hRS 0 (by omega)] at e0
  have r0 : r 0 = 12 := by omega
  have c1 : carry r 1 = 1 := by omega
  rcases cell r H 1 hr (by omega) with
    ⟨_c1b, c2b, _b1b, b2b, ec1, eb1⟩
  change carry r 2 ≤ 1 at c2b
  change backCarry r H 2 ≤ 1 at b2b
  change carry r 2 = (r 1 + carry r 1) / 10 at ec1
  change backCarry r H 1 = (r 1 + backCarry r H 2) / 10 at eb1
  have e1 := grows r S H 1 hr hg hRS (by decide) (by omega)
  change S 1 + 10 * (carry r 2 + backCarry r H 0) =
    r 1 + r 0 + carry r 1 + backCarry r H 1 at e1
  have split1 :
      (r 1 = 1 ∧ carry r 2 = 0 ∧ backCarry r H 1 = 0) ∨
      (r 1 = 10 ∧ carry r 2 = 1 ∧ backCarry r H 1 = 1) := by
    omega
  rcases split1 with hSmall | hLarge
  · exact ⟨r0, Or.inl hSmall.1⟩
  · rcases hLarge with ⟨r1, c2, b1⟩
    rcases cell r H 2 hr (by omega) with
      ⟨_c2b, c3b, _b2b, b3b, ec2, eb2⟩
    change carry r 3 ≤ 1 at c3b
    change backCarry r H 3 ≤ 1 at b3b
    change carry r 3 = (r 2 + carry r 2) / 10 at ec2
    change backCarry r H 2 = (r 2 + backCarry r H 3) / 10 at eb2
    have r2b : r 2 ≤ 18 := hr.2.2.1 2 (by omega)
    have e2 := grows r S H 2 hr hg hRS (by decide) (by omega)
    change S 2 + 10 * (carry r 3 + backCarry r H 1) =
      r 2 + r 1 + carry r 2 + backCarry r H 2 at e2
    have r2 : r 2 = 18 := by omega
    have c3 : carry r 3 = 1 := by omega
    have b2 : backCarry r H 2 = 1 := by omega
    rcases cell r H 3 hr (by omega) with
      ⟨_c3b, c4b, _b3b, b4b, ec3, eb3⟩
    change carry r 4 ≤ 1 at c4b
    change backCarry r H 4 ≤ 1 at b4b
    change carry r 4 = (r 3 + carry r 3) / 10 at ec3
    change backCarry r H 3 = (r 3 + backCarry r H 4) / 10 at eb3
    have e3 := grows r S H 3 hr hg hRS (by decide) (by omega)
    change S 3 + 10 * (carry r 4 + backCarry r H 2) =
      r 3 + r 2 + carry r 3 + backCarry r H 3 at e3
    have r3 : r 3 = 0 ∨ r 3 = 9 := by omega
    exact ⟨r0, Or.inr ⟨r1, r2, r3⟩⟩

private theorem earlier_image_prefix
    (q r S : Nat → Nat) (N H K : Nat)
    (hq : Admissible N q)
    (hH : nextWidth q N = H)
    (hQR : ∀ i, i < H → nextColumns q N i = r i)
    (hK : nextWidth r H = K)
    (hRS : ∀ i, i < K → nextColumns r H i = S i)
    (hK9 : 9 ≤ K)
    (h0 : S 0 = 3) (h1 : S 1 = 4)
    (h2 : S 2 = 10) (h3 : S 3 = 9) :
    carry q N = 0 ∧ N = H ∧ H + 1 = K ∧ carry r H = 1 ∧
      q 0 = 6 ∧
      (q 1 = 0 ∨ (q 1 = 5 ∧ q 2 = 9 ∧ (q 3 = 0 ∨ q 3 = 4))) := by
  have old := two_step_three_four_ten_source_lower q r S N H K
    hq hH hQR hK hRS (by omega) h0 h1 h2
  have hg : carry r H = 1 := old.1
  have computed := NormalizationBridge.admissible_next q N hq
  rw [hH] at computed
  have hr : Admissible H r :=
    NormalizationBridge.admissible_congr H (nextColumns q N) r computed hQR
  have hKH : K = H + 1 := by
    simpa only [nextWidth, hg, Nat.one_ne_zero, if_false] using hK.symm
  have mapR : ∀ i, i < H + 1 → nextColumns r H i = S i := by
    intro i hi
    exact hRS i (by omega)
  have pref := last_growing_prefix r S H hr (by omega) hg mapR h0 h1 h2 h3
  have r0 : r 0 = 12 := pref.1
  have modeBound : carry q N ≤ 1 :=
    carry_bounded q N hq.2.2.1 N (by omega)
  have hng : carry q N = 0 := by
    by_cases hZero : carry q N = 0
    · exact hZero
    · have hgq : carry q N = 1 := by omega
      have e0 := next_column_overflow_outer q N hq.1 hgq
      rw [hQR 0 (by omega)] at e0
      have low := column_equation q 0
      change output q 0 + 10 * carry q 1 = q 0 + carry q 0 at low
      have out := output_bounded q 0
      have low0 : carry q 0 = 0 := rfl
      omega
  have hHN : H = N := by
    simpa only [nextWidth, hng, if_true] using hH.symm
  have mapQ : ∀ i, i < N → nextColumns q N i = r i := by
    intro i hi
    exact hQR i (by omega)
  have c0 : carry q 0 = 0 := rfl
  have b0 : backCarry q N 0 = 0 := by
    exact hng
  rcases cell q N 0 hq (by omega) with
    ⟨_c0b, c1b, _b0b, b1b, ec0, eb0⟩
  change carry q 1 ≤ 1 at c1b
  change backCarry q N 1 ≤ 1 at b1b
  change carry q 1 = (q 0 + carry q 0) / 10 at ec0
  change backCarry q N 0 = (q 0 + backCarry q N 1) / 10 at eb0
  have e0 := no_grow q r N 0 hq hng mapQ (by omega)
  change r 0 + 10 * (carry q 1 + backCarry q N 0) =
    2 * q 0 + carry q 0 + backCarry q N 1 at e0
  have q0 : q 0 = 6 := by omega
  have c1 : carry q 1 = 0 := by omega
  have b1 : backCarry q N 1 = 0 := by omega
  rcases cell q N 1 hq (by omega) with
    ⟨_c1b, c2b, _b1b, b2b, ec1, eb1⟩
  change carry q 2 ≤ 1 at c2b
  change backCarry q N 2 ≤ 1 at b2b
  change carry q 2 = (q 1 + carry q 1) / 10 at ec1
  change backCarry q N 1 = (q 1 + backCarry q N 2) / 10 at eb1
  have e1 := no_grow q r N 1 hq hng mapQ (by omega)
  change r 1 + 10 * (carry q 2 + backCarry q N 1) =
    2 * q 1 + carry q 1 + backCarry q N 2 at e1
  have shape : q 1 = 0 ∨
      (q 1 = 5 ∧ q 2 = 9 ∧ (q 3 = 0 ∨ q 3 = 4)) := by
    rcases pref.2 with r1 | hLarge
    · left
      omega
    · rcases hLarge with ⟨r1, r2, r3⟩
      have q1 : q 1 = 5 := by omega
      have c2 : carry q 2 = 0 := by omega
      have b2 : backCarry q N 2 = 0 := by omega
      rcases cell q N 2 hq (by omega) with
        ⟨_c2b, c3b, _b2b, b3b, ec2, eb2⟩
      change carry q 3 = (q 2 + carry q 2) / 10 at ec2
      change backCarry q N 2 = (q 2 + backCarry q N 3) / 10 at eb2
      have e2 := no_grow q r N 2 hq hng mapQ (by omega)
      change r 2 + 10 * (carry q 3 + backCarry q N 2) =
        2 * q 2 + carry q 2 + backCarry q N 3 at e2
      have q2 : q 2 = 9 := by omega
      have c3 : carry q 3 = 0 := by omega
      have b3 : backCarry q N 3 = 0 := by omega
      rcases cell q N 3 hq (by omega) with
        ⟨_c3b, c4b, _b3b, b4b, ec3, eb3⟩
      change carry q 4 ≤ 1 at c4b
      change backCarry q N 4 ≤ 1 at b4b
      change carry q 4 = (q 3 + carry q 3) / 10 at ec3
      change backCarry q N 3 = (q 3 + backCarry q N 4) / 10 at eb3
      have e3 := no_grow q r N 3 hq hng mapQ (by omega)
      change r 3 + 10 * (carry q 4 + backCarry q N 3) =
        2 * q 3 + carry q 3 + backCarry q N 4 at e3
      have q3 : q 3 = 0 ∨ q 3 = 4 := by
        rcases r3 with rZero | rNine
        · left
          omega
        · right
          omega
      exact Or.inr ⟨q1, q2, q3⟩
  exact ⟨hng, hHN.symm, hKH.symm, hg, q0, shape⟩

private theorem outer_six_earlier_source
    (T q : Nat → Nat) (M N : Nat)
    (hT : Admissible M T)
    (hN : nextWidth T M = N)
    (hTQ : ∀ i, i < N → nextColumns T M i = q i)
    (hN8 : 8 ≤ N) (hq0 : q 0 = 6)
    (hShape : q 1 = 0 ∨
      (q 1 = 5 ∧ q 2 = 9 ∧ (q 3 = 0 ∨ q 3 = 4))) :
    carry T M = 0 ∧ M = N ∧ T 0 = 3 ∧
      (T 1 = 0 ∨ T 1 = 2) := by
  have cb : carry T M ≤ 1 :=
    carry_bounded T M hT.2.2.1 M (by omega)
  have modes : carry T M = 0 ∨ carry T M = 1 := by omega
  have c0 : carry T 0 = 0 := rfl
  rcases modes with hng | hg
  · have hNM : N = M := by
      simpa only [nextWidth, hng, if_true] using hN.symm
    have mapT : ∀ i, i < M → nextColumns T M i = q i := by
      intro i hi
      exact hTQ i (by omega)
    have b0 : backCarry T M 0 = 0 := by
      exact hng
    rcases cell T M 0 hT (by omega) with
      ⟨_c0b, c1b, _b0b, b1b, ec0, eb0⟩
    change carry T 1 ≤ 1 at c1b
    change backCarry T M 1 ≤ 1 at b1b
    change carry T 1 = (T 0 + carry T 0) / 10 at ec0
    change backCarry T M 0 = (T 0 + backCarry T M 1) / 10 at eb0
    have e0 := no_grow T q M 0 hT hng mapT (by omega)
    change q 0 + 10 * (carry T 1 + backCarry T M 0) =
      2 * T 0 + carry T 0 + backCarry T M 1 at e0
    have t0 : T 0 = 3 := by omega
    have c1 : carry T 1 = 0 := by omega
    have b1 : backCarry T M 1 = 0 := by omega
    rcases cell T M 1 hT (by omega) with
      ⟨_c1b, c2b, _b1b, b2b, ec1, eb1⟩
    change carry T 2 ≤ 1 at c2b
    change backCarry T M 2 ≤ 1 at b2b
    change carry T 2 = (T 1 + carry T 1) / 10 at ec1
    change backCarry T M 1 = (T 1 + backCarry T M 2) / 10 at eb1
    have e1 := no_grow T q M 1 hT hng mapT (by omega)
    change q 1 + 10 * (carry T 2 + backCarry T M 1) =
      2 * T 1 + carry T 1 + backCarry T M 2 at e1
    have t1 : T 1 = 0 ∨ T 1 = 2 := by
      rcases hShape with qZero | qFive
      · left
        omega
      · have q1 : q 1 = 5 := qFive.1
        right
        omega
    exact ⟨hng, hNM.symm, t0, t1⟩
  · have hNM : N = M + 1 := by
      simpa only [nextWidth, hg, Nat.one_ne_zero, if_false] using hN.symm
    have mapT : ∀ i, i < M + 1 → nextColumns T M i = q i := by
      intro i hi
      exact hTQ i (by omega)
    have b0 : backCarry T M 0 = 1 := by
      exact hg
    rcases cell T M 0 hT (by omega) with
      ⟨_c0b, c1b, _b0b, b1b, ec0, eb0⟩
    change carry T 1 ≤ 1 at c1b
    change backCarry T M 1 ≤ 1 at b1b
    change carry T 1 = (T 0 + carry T 0) / 10 at ec0
    change backCarry T M 0 = (T 0 + backCarry T M 1) / 10 at eb0
    have e0 := next_column_overflow_outer T M hT.1 hg
    rw [hTQ 0 (by omega)] at e0
    have t0 : T 0 = 15 := by omega
    have c1 : carry T 1 = 1 := by omega
    rcases cell T M 1 hT (by omega) with
      ⟨_c1b, c2b, _b1b, b2b, ec1, eb1⟩
    change carry T 2 = (T 1 + carry T 1) / 10 at ec1
    change backCarry T M 1 = (T 1 + backCarry T M 2) / 10 at eb1
    have e1 := grows T q M 1 hT hg mapT (by decide) (by omega)
    change q 1 + 10 * (carry T 2 + backCarry T M 0) =
      T 1 + T 0 + carry T 1 + backCarry T M 1 at e1
    exfalso
    rcases hShape with qZero | qFive
    · omega
    · rcases qFive with ⟨q1, q2, q3⟩
      have t1 : T 1 = 9 := by omega
      have c2 : carry T 2 = 1 := by omega
      have b1 : backCarry T M 1 = 0 := by omega
      have b2 : backCarry T M 2 = 0 := by omega
      rcases cell T M 2 hT (by omega) with
        ⟨_c2b, c3b, _b2b, b3b, ec2, eb2⟩
      change carry T 3 = (T 2 + carry T 2) / 10 at ec2
      change backCarry T M 2 = (T 2 + backCarry T M 3) / 10 at eb2
      have e2 := grows T q M 2 hT hg mapT (by decide) (by omega)
      change q 2 + 10 * (carry T 3 + backCarry T M 1) =
        T 2 + T 1 + carry T 2 + backCarry T M 2 at e2
      have t2 : T 2 = 9 := by omega
      have c3 : carry T 3 = 1 := by omega
      have b3 : backCarry T M 3 = 0 := by omega
      rcases cell T M 3 hT (by omega) with
        ⟨_c3b, c4b, _b3b, b4b, ec3, eb3⟩
      change carry T 4 = (T 3 + carry T 3) / 10 at ec3
      change backCarry T M 3 = (T 3 + backCarry T M 4) / 10 at eb3
      have e3 := grows T q M 3 hT hg mapT (by decide) (by omega)
      change q 3 + 10 * (carry T 4 + backCarry T M 2) =
        T 3 + T 2 + carry T 3 + backCarry T M 3 at e3
      rcases q3 with qZero | qFour
      · omega
      · omega

/-- Adding one genuine earlier predecessor forces mode sequence0/0/1
and an outer3, second0-or2 prefix in that earlier row. These are
necessary conditions; neither alternative is declared impossible. -/
theorem three_step_fixed_nine_source_restriction
    (T q r S : Nat → Nat) (M N H K : Nat)
    (hT : Admissible M T)
    (hN : nextWidth T M = N)
    (hTQ : ∀ i, i < N → nextColumns T M i = q i)
    (hH : nextWidth q N = H)
    (hQR : ∀ i, i < H → nextColumns q N i = r i)
    (hK : nextWidth r H = K)
    (hRS : ∀ i, i < K → nextColumns r H i = S i)
    (hK9 : 9 ≤ K)
    (h0 : S 0 = 3) (h1 : S 1 = 4)
    (h2 : S 2 = 10) (h3 : S 3 = 9) :
    M = N ∧ N = H ∧ H + 1 = K ∧
      carry T M = 0 ∧ carry q N = 0 ∧ carry r H = 1 ∧
      T 0 = 3 ∧ (T 1 = 0 ∨ T 1 = 2) ∧
      q 0 = 6 ∧
      (q 1 = 0 ∨ (q 1 = 5 ∧ q 2 = 9 ∧ (q 3 = 0 ∨ q 3 = 4))) := by
  have computed := NormalizationBridge.admissible_next T M hT
  rw [hN] at computed
  have hq : Admissible N q :=
    NormalizationBridge.admissible_congr N (nextColumns T M) q computed hTQ
  have hPrev := earlier_image_prefix q r S N H K hq hH hQR hK hRS
    hK9 h0 h1 h2 h3
  rcases hPrev with ⟨qNG, hNH, hHK, rGrow, q0, qShape⟩
  have hEarlier := outer_six_earlier_source T q M N hT hN hTQ
    (by omega) q0 qShape
  rcases hEarlier with ⟨tNG, hMN, t0, t1⟩
  exact ⟨hMN, hNH, hHK, tNG, qNG, rGrow, t0, t1, q0, qShape⟩

#print axioms three_step_fixed_nine_source_restriction

end Direct196Nongrowth.KFourUnitFourZeroThirdEarlierStepCore
