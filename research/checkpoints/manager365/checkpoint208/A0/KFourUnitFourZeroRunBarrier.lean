import P196.Direct196Nongrowth.KFourUnitFourZeroRunProgress

/-! A parameter-uniform exclusion of a stable zero interval after the
single positive bridge of the SAME A0/B9/G0 arm. The positive bridge,
all room bounds, and both incoming A alternatives are derived.
SOURCE_ONLY_UNCOMPILED. No global descent or actual196 occurrence is claimed. -/
namespace Direct196Nongrowth.KFourUnitFourZeroRunBarrier

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourUnitFourCoupledExitCore
open Direct196Nongrowth.KFourUnitFourSecondBoundaryPauseCore
open Direct196Nongrowth.KFourUnitFourZeroRunProgress

set_option autoImplicit false
set_option Elab.async false

private theorem progress_backward (q : Nat → Nat) (L a : Nat)
    (hq : Admissible L q) (ha : a < L) :
    backCarry q L a = (q a + backCarry q L (a + 1)) / 10 := by
  have h := (folded_carry_transition q L a ha hq.2.2.2.1).2
  have hIndex : L - (a + 1) = L - 1 - a := by omega
  simpa only [backCarry, hIndex] using h

private theorem progress_small_back (q : Nat → Nat) (L a : Nat)
    (hq : Admissible L q) (ha : a < L) (hSmall : q a ≤ 8) :
    backCarry q L a = 0 := by
  have h := progress_backward q L a hq ha
  have hBit := backCarry_bounded q L (a + 1) hq.2.2.1
  omega

private theorem progress_small_low (q : Nat → Nat) (L a : Nat)
    (hq : Admissible L q) (ha : a < L) (hSmall : q a ≤ 8) :
    carry q (a + 1) = 0 := by
  have hBit := carry_bounded q L hq.2.2.1 a (by omega)
  change (q a + carry q a) / 10 = 0
  omega

private theorem progress_ng (q : Nat → Nat) (L a : Nat)
    (hq : Admissible L q) (ha : a < L) (hNG : carry q L = 0) :
    nextColumns q L a + 10 * (carry q (a + 1) + backCarry q L a) =
      2 * q a + carry q a + backCarry q L (a + 1) := by
  have h := next_column_no_overflow q L a ha hq.2.2.2.1 hNG
  have hIndex : L - (a + 1) = L - 1 - a := by omega
  simpa only [backCarry, hIndex] using h

private theorem progress_grow (q z : Nat → Nat) (L a : Nat)
    (hq : Admissible L q) (hGrow : carry q L = 1)
    (hMap : ∀ i, i < L + 1 → nextColumns q L i = z i)
    (ha0 : 0 < a) (ha : a < L) :
    z a + 10 * (carry q (a + 1) + backCarry q L (a - 1)) =
      q a + q (a - 1) + carry q a + backCarry q L a := by
  have h := next_column_overflow_interior q L a ha0 ha hq.2.2.2.1 hGrow
  rw [hMap a (by omega)] at h
  have hIndex : L - (a - 1) = L - a + 1 := by omega
  simpa only [backCarry, hIndex] using h

private theorem bridge_digit_scalar (x l b bn c o v : Nat)
    (hb : b ≤ 1) (hbn : bn ≤ 1) (ho : o ≤ 9)
    (hHigh : 10 * b = x + bn) (hLow : o + 10 * c = x + l)
    (hv : v ≤ 8)
    (hState : (l = 0 ∧ v = o + 1 + b) ∨
      (l = 1 ∧ v = o + b)) :
    v = 1 ∨ v = 2 := by
  have hx : x = 0 ∨ x = 9 ∨ x = 10 := by omega
  rcases hState with ⟨hl, hvEq⟩ | ⟨hl, hvEq⟩ <;>
    rcases hx with hx | hx | hx <;> omega

/-- A zero immediately after the bridge supplies its own strict source
room. The inherited A1/A10 alternatives restrict the bridge to1/2. -/
theorem stable_zero_bridge_from_incoming
    (A B : Nat → Nat) (V a : Nat)
    (hA : Admissible V A) (hGrow : carry A V = 1)
    (hMap : ∀ i, i < V + 1 → nextColumns A V i = B i)
    (hRoom : a + 2 < V + 1) (hZero : B (a + 2) = 0)
    (hSmall : B (a + 1) ≤ 8)
    (hState : (A a = 1 ∧ carry A (a + 1) = 0 ∧ backCarry A V a = 0) ∨
      (A a = 10 ∧ carry A (a + 1) = 1 ∧ backCarry A V a = 1)) :
    B (a + 1) = 1 ∨ B (a + 1) = 2 := by
  have hz : nextColumns A V (a + 2) = 0 := by
    rw [hMap (a + 2) hRoom, hZero]
  have hDigits := next_zero_overflow A V (a + 2) hA.1 hGrow hRoom hz
  have hStrict := hDigits.2.1
  have hBackZero : backOutput A V (a + 1) = 0 := by
    have hIndex : a + 2 - 1 = a + 1 := by omega
    simpa only [hIndex] using hDigits.2.2.2
  have hBack := back_column_equation A V (a + 1) hA.2.2.2.1 (by omega)
  have hLow := column_equation A (a + 1)
  have hEq := progress_grow A B V (a + 1) hA hGrow hMap (by omega) (by omega)
  have hPrev : a + 1 - 1 = a := by omega
  simp only [hPrev, Nat.add_assoc] at hEq hBack hLow
  have hBit := backCarry_bounded A V (a + 1) hA.2.2.1
  have hInner := backCarry_bounded A V (a + 2) hA.2.2.1
  have hOutput := output_bounded A (a + 1)
  apply bridge_digit_scalar (A (a + 1)) (carry A (a + 1))
    (backCarry A V (a + 1)) (backCarry A V (a + 2))
    (carry A (a + 2)) (output A (a + 1)) (B (a + 1))
    hBit hInner hOutput (by omega) (by omega) hSmall
  rcases hState with ⟨hValue, hLowCarry, hBackCarry⟩ | ⟨hValue, hLowCarry, hBackCarry⟩
  · exact Or.inl ⟨hLowCarry, by omega⟩
  · exact Or.inr ⟨hLowCarry, by omega⟩

open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveResetCore
open Direct196Nongrowth.KFourPositiveExitResetCore

private theorem terminal_three_five_bridge_false
    (E : Nat → Nat) (L a : Nat)
    (hC : LowWordContext E L) (hRoom : a + 3 < L)
    (hNine : E a = 9) (hEl : carry E a = 1)
    (hFl : carry (row1 E L) a = 0)
    (hHl : carry (row2 E L) a = 0)
    (hPair : (E (a + 1) = 3 ∧ E (a + 2) = 3) ∨
      (E (a + 1) = 5 ∧ E (a + 2) = 5))
    (hZero : E (a + 3) = 0) : False := by
  let F := row1 E L
  let H := row2 E L
  have hF : Admissible L F := by
    simpa only [F, row1, nextWidth, hC.source_nongrowing, if_true] using
      NormalizationBridge.admissible_next E L hC.admissible
  have hH : Admissible L H := by
    simpa only [H, F, row2, nextWidth, hC.first_nongrowing, if_true] using
      NormalizationBridge.admissible_next F L hF
  have hFNG : carry F L = 0 := hC.first_nongrowing
  have hHNG : carry H L = 0 := hC.second_nongrowing
  have hFl0 : carry F a = 0 := hFl
  have hHl0 : carry H a = 0 := hHl
  rcases hPair with ⟨hOne, hTwo⟩ | ⟨hOne, hTwo⟩
  · have hEl1 : carry E (a + 1) = 1 := by
      change (E a + carry E a) / 10 = 1
      simp only [hNine, hEl, Nat.reduceAdd, Nat.reduceDiv]
    have hEl2 : carry E (a + 2) = 0 := by
      simpa only [Nat.add_assoc] using
        progress_small_low E L (a + 1) hC.admissible (by omega) (by omega)
    have hEl3 : carry E (a + 3) = 0 := by
      simpa only [Nat.add_assoc] using
        progress_small_low E L (a + 2) hC.admissible (by omega) (by omega)
    have hEl4 : carry E (a + 4) = 0 := by
      simpa only [Nat.add_assoc] using
        progress_small_low E L (a + 3) hC.admissible hRoom (by omega)
    have hEb1 : backCarry E L (a + 1) = 0 :=
      progress_small_back E L (a + 1) hC.admissible (by omega) (by omega)
    have hEb2 : backCarry E L (a + 2) = 0 :=
      progress_small_back E L (a + 2) hC.admissible (by omega) (by omega)
    have hEb3 : backCarry E L (a + 3) = 0 :=
      progress_small_back E L (a + 3) hC.admissible hRoom (by omega)
    have hEb0 : backCarry E L a = 0 := by
      simpa only [hNine, hEb1, Nat.reduceAdd, Nat.reduceDiv] using
        progress_backward E L a hC.admissible (by omega)
    have e0 := progress_ng E L a hC.admissible (by omega) hC.source_nongrowing
    have e1 := progress_ng E L (a + 1) hC.admissible (by omega) hC.source_nongrowing
    have e2 := progress_ng E L (a + 2) hC.admissible (by omega) hC.source_nongrowing
    have e3 := progress_ng E L (a + 3) hC.admissible hRoom hC.source_nongrowing
    change F a + 10 * (carry E (a + 1) + backCarry E L a) =
      2 * E a + carry E a + backCarry E L (a + 1) at e0
    change F (a + 1) + 10 * (carry E (a + 1 + 1) + backCarry E L (a + 1)) =
      2 * E (a + 1) + carry E (a + 1) + backCarry E L (a + 1 + 1) at e1
    change F (a + 2) + 10 * (carry E (a + 2 + 1) + backCarry E L (a + 2)) =
      2 * E (a + 2) + carry E (a + 2) + backCarry E L (a + 2 + 1) at e2
    change F (a + 3) + 10 * (carry E (a + 3 + 1) + backCarry E L (a + 3)) =
      2 * E (a + 3) + carry E (a + 3) + backCarry E L (a + 3 + 1) at e3
    simp only [Nat.add_assoc] at e1 e2 e3
    have hF0 : F a = 9 := by omega
    have hF1 : F (a + 1) = 7 := by omega
    have hF2 : F (a + 2) = 6 := by omega
    have hEBit := backCarry_bounded E L (a + 4) hC.admissible.2.2.1
    have hF3 : F (a + 3) ≤ 1 := by omega
    have hFb3 : backCarry F L (a + 3) = 0 :=
      progress_small_back F L (a + 3) hF hRoom (by omega)
    have hFb2 : backCarry F L (a + 2) = 0 := by
      have h := progress_backward F L (a + 2) hF (by omega)
      simpa only [Nat.add_assoc, hF2, hFb3, Nat.reduceAdd, Nat.reduceDiv] using h
    have hFb1 : backCarry F L (a + 1) = 0 := by
      have h := progress_backward F L (a + 1) hF (by omega)
      simpa only [Nat.add_assoc, hF1, hFb2, Nat.reduceAdd, Nat.reduceDiv] using h
    have hFb0 : backCarry F L a = 0 := by
      simpa only [hF0, hFb1, Nat.reduceAdd, Nat.reduceDiv] using
        progress_backward F L a hF (by omega)
    have hFl1 : carry F (a + 1) = 0 := by
      change (F a + carry F a) / 10 = 0
      simp only [hF0, hFl0, Nat.reduceAdd, Nat.reduceDiv]
    have hFl2 : carry F (a + 2) = 0 := by
      have h : carry F (a + 1 + 1) = 0 := by
        change (F (a + 1) + carry F (a + 1)) / 10 = 0
        simp only [hF1, hFl1, Nat.reduceAdd, Nat.reduceDiv]
      simpa only [Nat.add_assoc] using h
    have f0 := progress_ng F L a hF (by omega) hFNG
    have f1 := progress_ng F L (a + 1) hF (by omega) hFNG
    change H a + 10 * (carry F (a + 1) + backCarry F L a) =
      2 * F a + carry F a + backCarry F L (a + 1) at f0
    change H (a + 1) + 10 * (carry F (a + 1 + 1) + backCarry F L (a + 1)) =
      2 * F (a + 1) + carry F (a + 1) + backCarry F L (a + 1 + 1) at f1
    simp only [Nat.add_assoc] at f1
    have hH0 : H a = 18 := by omega
    have hH1 : H (a + 1) = 14 := by omega
    have hHb1Bit := backCarry_bounded H L (a + 1) hH.2.2.1
    have hHb0 : backCarry H L a = 1 := by
      have h := progress_backward H L a hH (by omega)
      rw [hH0] at h
      omega
    have hHl1 : carry H (a + 1) = 1 := by
      change (H a + carry H a) / 10 = 1
      simp only [hH0, hHl0, Nat.reduceAdd, Nat.reduceDiv]
    have h0 := progress_ng H L a hH (by omega) hHNG
    change row3 E L a + 10 * (carry H (a + 1) + backCarry H L a) =
      2 * H a + carry H a + backCarry H L (a + 1) at h0
    have hFinal := hC.whole_low a (by omega)
    omega
  · have hEl1 : carry E (a + 1) = 1 := by
      change (E a + carry E a) / 10 = 1
      simp only [hNine, hEl, Nat.reduceAdd, Nat.reduceDiv]
    have hEl2 : carry E (a + 2) = 0 := by
      simpa only [Nat.add_assoc] using
        progress_small_low E L (a + 1) hC.admissible (by omega) (by omega)
    have hEl3 : carry E (a + 3) = 0 := by
      simpa only [Nat.add_assoc] using
        progress_small_low E L (a + 2) hC.admissible (by omega) (by omega)
    have hEl4 : carry E (a + 4) = 0 := by
      simpa only [Nat.add_assoc] using
        progress_small_low E L (a + 3) hC.admissible hRoom (by omega)
    have hEb1 : backCarry E L (a + 1) = 0 :=
      progress_small_back E L (a + 1) hC.admissible (by omega) (by omega)
    have hEb2 : backCarry E L (a + 2) = 0 :=
      progress_small_back E L (a + 2) hC.admissible (by omega) (by omega)
    have hEb3 : backCarry E L (a + 3) = 0 :=
      progress_small_back E L (a + 3) hC.admissible hRoom (by omega)
    have hEb0 : backCarry E L a = 0 := by
      simpa only [hNine, hEb1, Nat.reduceAdd, Nat.reduceDiv] using
        progress_backward E L a hC.admissible (by omega)
    have e0 := progress_ng E L a hC.admissible (by omega) hC.source_nongrowing
    have e1 := progress_ng E L (a + 1) hC.admissible (by omega) hC.source_nongrowing
    have e2 := progress_ng E L (a + 2) hC.admissible (by omega) hC.source_nongrowing
    have e3 := progress_ng E L (a + 3) hC.admissible hRoom hC.source_nongrowing
    change F a + 10 * (carry E (a + 1) + backCarry E L a) =
      2 * E a + carry E a + backCarry E L (a + 1) at e0
    change F (a + 1) + 10 * (carry E (a + 1 + 1) + backCarry E L (a + 1)) =
      2 * E (a + 1) + carry E (a + 1) + backCarry E L (a + 1 + 1) at e1
    change F (a + 2) + 10 * (carry E (a + 2 + 1) + backCarry E L (a + 2)) =
      2 * E (a + 2) + carry E (a + 2) + backCarry E L (a + 2 + 1) at e2
    change F (a + 3) + 10 * (carry E (a + 3 + 1) + backCarry E L (a + 3)) =
      2 * E (a + 3) + carry E (a + 3) + backCarry E L (a + 3 + 1) at e3
    simp only [Nat.add_assoc] at e1 e2 e3
    have hF0 : F a = 9 := by omega
    have hF1 : F (a + 1) = 11 := by omega
    have hF2 : F (a + 2) = 10 := by omega
    have hEBit := backCarry_bounded E L (a + 4) hC.admissible.2.2.1
    have hF3 : F (a + 3) ≤ 1 := by omega
    have hFb3 : backCarry F L (a + 3) = 0 :=
      progress_small_back F L (a + 3) hF hRoom (by omega)
    have hFb2 : backCarry F L (a + 2) = 1 := by
      have h := progress_backward F L (a + 2) hF (by omega)
      simpa only [Nat.add_assoc, hF2, hFb3, Nat.reduceAdd, Nat.reduceDiv] using h
    have hFb1 : backCarry F L (a + 1) = 1 := by
      have h := progress_backward F L (a + 1) hF (by omega)
      simpa only [Nat.add_assoc, hF1, hFb2, Nat.reduceAdd, Nat.reduceDiv] using h
    have hFb0 : backCarry F L a = 1 := by
      simpa only [hF0, hFb1, Nat.reduceAdd, Nat.reduceDiv] using
        progress_backward F L a hF (by omega)
    have hFl1 : carry F (a + 1) = 0 := by
      change (F a + carry F a) / 10 = 0
      simp only [hF0, hFl0, Nat.reduceAdd, Nat.reduceDiv]
    have hFl2 : carry F (a + 2) = 1 := by
      have h : carry F (a + 1 + 1) = 1 := by
        change (F (a + 1) + carry F (a + 1)) / 10 = 1
        simp only [hF1, hFl1, Nat.reduceAdd, Nat.reduceDiv]
      simpa only [Nat.add_assoc] using h
    have f0 := progress_ng F L a hF (by omega) hFNG
    have f1 := progress_ng F L (a + 1) hF (by omega) hFNG
    change H a + 10 * (carry F (a + 1) + backCarry F L a) =
      2 * F a + carry F a + backCarry F L (a + 1) at f0
    change H (a + 1) + 10 * (carry F (a + 1 + 1) + backCarry F L (a + 1)) =
      2 * F (a + 1) + carry F (a + 1) + backCarry F L (a + 1 + 1) at f1
    simp only [Nat.add_assoc] at f1
    have hH0 : H a = 9 := by omega
    have hH1 : H (a + 1) = 3 := by omega
    have hHb1 : backCarry H L (a + 1) = 0 :=
      progress_small_back H L (a + 1) hH (by omega) (by omega)
    have hHb0 : backCarry H L a = 0 := by
      simpa only [hH0, hHb1, Nat.reduceAdd, Nat.reduceDiv] using
        progress_backward H L a hH (by omega)
    have hHl1 : carry H (a + 1) = 0 := by
      change (H a + carry H a) / 10 = 0
      simp only [hH0, hHl0, Nat.reduceAdd, Nat.reduceDiv]
    have h0 := progress_ng H L a hH (by omega) hHNG
    change row3 E L a + 10 * (carry H (a + 1) + backCarry H L a) =
      2 * H a + carry H a + backCarry H L (a + 1) at h0
    have hFinal := hC.whole_low a (by omega)
    omega

private theorem retained_zero_incoming_state
    (Q Z Y A B G E : Nat → Nat) (K U i : Nat)
    (hC : CoupledRows A B G E (K + 1) U) (hi : i + 5 < K)
    (hOld : LargeEightZeroSmallPorts Q Z Y A B G E K U i)
    (hBNine : B (i + 5) = 9) (hGZero : G (i + 6) = 0) :
    (A (i + 6) = 1 ∧ carry A (i + 7) = 0 ∧
      backCarry A (K + 1) (i + 6) = 0) ∨
    (A (i + 6) = 10 ∧ carry A (i + 7) = 1 ∧
      backCarry A (K + 1) (i + 6) = 1) := by
  have hWidth := hC.width
  have hProgress := large_eight_zero_run_progress Q Z Y A B G E K U i hC hi hOld
  have hTen := (hProgress.transient hBNine hGZero).1
  have hNext := hOld.old_unit.old_terminal.old_successor
  have hMap : ∀ n, n < (K + 1) + 1 → nextColumns A (K + 1) n = B n := by
    intro n hn
    exact hC.incoming_columns n (by omega)
  have hEq := progress_grow A B (K + 1) (i + 6)
    hC.incoming_admissible hC.incoming_growing hMap (by omega) (by omega)
  have hIndex : i + 6 - 1 = i + 5 := by omega
  simp only [hIndex, Nat.add_assoc] at hEq
  have hBack := progress_backward A (K + 1) (i + 6)
    hC.incoming_admissible (by omega)
  simp only [Nat.add_assoc] at hBack
  have hBackBit := backCarry_bounded A (K + 1) (i + 6)
    hC.incoming_admissible.2.2.1
  have hInnerBit := backCarry_bounded A (K + 1) (i + 7)
    hC.incoming_admissible.2.2.1
  have hNextBit := carry_bounded A (K + 1) hC.incoming_admissible.2.2.1
    (i + 7) (by omega)
  rcases hNext.incoming_cases with hNine | hEighteen
  · rcases hNine with ⟨hANine, hBJoin, hALow⟩
    have hPrevBack : backCarry A (K + 1) (i + 5) = 0 := by omega
    have hPrev := progress_backward A (K + 1) (i + 5)
      hC.incoming_admissible (by omega)
    simp only [Nat.add_assoc] at hPrev
    have hCurrentBack : backCarry A (K + 1) (i + 6) = 0 := by omega
    have hSmall : A (i + 6) ≤ 9 := by omega
    exact Or.inl ⟨by omega, by omega, hCurrentBack⟩
  · rcases hEighteen with ⟨hAValue, hPrevBack, _hBValue, hALow⟩
    by_cases hCurrentBack : backCarry A (K + 1) (i + 6) = 0
    · have hSmall : A (i + 6) ≤ 9 := by omega
      exact Or.inl ⟨by omega, by omega, hCurrentBack⟩
    · have hCurrentOne : backCarry A (K + 1) (i + 6) = 1 := by omega
      have hLarge : 9 ≤ A (i + 6) := by omega
      exact Or.inr ⟨by omega, by omega, hCurrentOne⟩

private theorem three_five_middle_bridge_emission
    (G E : Nat → Nat) (U a : Nat)
    (hG : Admissible U G) (hGrow : carry G U = 1)
    (hMap : ∀ n, n < U + 1 → nextColumns G U n = E n)
    (hRoom : a + 3 < U)
    (hZero : G a = 0) (hBridge : G (a + 1) = 3 ∨ G (a + 1) = 5)
    (hZeroTwo : G (a + 2) = 0) (hZeroThree : G (a + 3) = 0) :
    E (a + 1) = G (a + 1) ∧ E (a + 2) = G (a + 1) ∧ E (a + 3) = 0 := by
  have hSmall : G (a + 1) ≤ 5 := by
    rcases hBridge with h3 | h5 <;> omega
  have hLow1 : carry G (a + 1) = 0 :=
    progress_small_low G U a hG (by omega) (by omega)
  have hLow2 : carry G (a + 2) = 0 := by
    simpa only [Nat.add_assoc] using
      progress_small_low G U (a + 1) hG (by omega) (by omega)
  have hLow3 : carry G (a + 3) = 0 := by
    simpa only [Nat.add_assoc] using
      progress_small_low G U (a + 2) hG (by omega) (by omega)
  have hLow4 : carry G (a + 4) = 0 := by
    simpa only [Nat.add_assoc] using
      progress_small_low G U (a + 3) hG hRoom (by omega)
  have hBack0 : backCarry G U a = 0 :=
    progress_small_back G U a hG (by omega) (by omega)
  have hBack1 : backCarry G U (a + 1) = 0 :=
    progress_small_back G U (a + 1) hG (by omega) (by omega)
  have hBack2 : backCarry G U (a + 2) = 0 :=
    progress_small_back G U (a + 2) hG (by omega) (by omega)
  have hBack3 : backCarry G U (a + 3) = 0 :=
    progress_small_back G U (a + 3) hG hRoom (by omega)
  have e1 := progress_grow G E U (a + 1) hG hGrow hMap (by omega) (by omega)
  have e2 := progress_grow G E U (a + 2) hG hGrow hMap (by omega) (by omega)
  have e3 := progress_grow G E U (a + 3) hG hGrow hMap (by omega) hRoom
  have h1 : a + 1 - 1 = a := by omega
  have h2 : a + 2 - 1 = a + 1 := by omega
  have h3 : a + 3 - 1 = a + 2 := by omega
  simp only [h1, h2, h3, Nat.add_assoc] at e1 e2 e3
  exact ⟨by omega, by omega, by omega⟩

/-- A stable zero interval of length at least2 cannot follow the transient
post-j zero after only one positive column. The source-nine option is
removed by the Foundation carry law; the source-zero option is removed
by the SAME A→B edge and final-low row. No later-k order is used. -/
theorem large_eight_zero_no_one_bridge_stable_run
    (Q Z Y A B G E : Nat → Nat) (K U i n : Nat)
    (hC : CoupledRows A B G E (K + 1) U) (hi : i + 5 < K)
    (hOld : LargeEightZeroSmallPorts Q Z Y A B G E K U i)
    (hBNine : B (i + 5) = 9) (hGZero : G (i + 6) = 0)
    (hn : 2 ≤ n) (hRoom : i + 8 + n ≤ U)
    (hBand : ∀ a, i + 8 ≤ a → a < i + 8 + n → G a = 0) : False := by
  have hWidth := hC.width
  have hProgress := large_eight_zero_run_progress Q Z Y A B G E K U i hC hi hOld
  have hStable := hProgress.stable_successor hBNine hGZero n hn hRoom hBand
  have hStableB := hStable.1
  have hBridgeSmall := hStable.2.2.2.1
  have hBridgeEq := hStable.2.2.2.2
  have hBZero : B (i + 8) = 0 := hStableB (i + 8) (by omega) (by omega)
  have hState := retained_zero_incoming_state Q Z Y A B G E K U i
    hC hi hOld hBNine hGZero
  have hMap : ∀ a, a < (K + 1) + 1 → nextColumns A (K + 1) a = B a := by
    intro a ha
    exact hC.incoming_columns a (by omega)
  have hBBridge := stable_zero_bridge_from_incoming A B (K + 1) (i + 6)
    hC.incoming_admissible hC.incoming_growing hMap (by omega)
    (by simpa only [Nat.add_assoc] using hBZero)
    (by simpa only [Nat.add_assoc] using hBridgeSmall)
    (by simpa only [Nat.add_assoc] using hState)
  simp only [Nat.add_assoc] at hBBridge
  have hGBridge : G (i + 7) = 3 ∨ G (i + 7) = 5 := by
    rcases hBBridge with h1 | h2
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hGTwo : G (i + 8) = 0 := hBand (i + 8) (by omega) (by omega)
  have hGThree : G (i + 9) = 0 := hBand (i + 9) (by omega) (by omega)
  have hEmission := three_five_middle_bridge_emission G E U (i + 6)
    hC.outgoing.middle_admissible hC.outgoing.middle_growing
    hC.outgoing.middle_columns (by omega) hGZero
    (by simpa only [Nat.add_assoc] using hGBridge)
    (by simpa only [Nat.add_assoc] using hGTwo)
    (by simpa only [Nat.add_assoc] using hGThree)
  simp only [Nat.add_assoc] at hEmission
  have hEmissionOne := hEmission.1
  have hEmissionTwo := hEmission.2.1
  have hEmissionThree := hEmission.2.2
  have hOldSmall := hOld.nine_case hBNine
  have hLow := hOldSmall.1
  have hECurrent : E (i + 6) = 9 := by
    have h := hOldSmall.2.2.1
    omega
  have hPair : (E (i + 7) = 3 ∧ E (i + 8) = 3) ∨
      (E (i + 7) = 5 ∧ E (i + 8) = 5) := by
    rcases hGBridge with h3 | h5
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  exact terminal_three_five_bridge_false E (U + 1) (i + 6)
    hC.final_low (by omega) hECurrent hLow.1 hLow.2.1 hLow.2.2
    (by simpa only [Nat.add_assoc] using hPair)
    (by simpa only [Nat.add_assoc] using hEmission.2.2)

#print axioms stable_zero_bridge_from_incoming
#print axioms large_eight_zero_no_one_bridge_stable_run


/-! A finite local relation for every column of an arbitrarily long
post-zero bridge. This is an exact projection of the SAME rows, not a
reachability certificate. The explicit loop below blocks a rank that
strictly decreases on every positive-middle relation edge; it does not show that the
loop is reachable from the retained entry or can reach a zero exit. -/

structure BridgeCut where
  previous_incoming : Nat
  previous_middle : Nat
  incoming_low : Nat
  incoming_back : Nat
  source_low : Nat
  source_back : Nat
  middle_low : Nat
  middle_back : Nat
  emitted_low : Nat
  emitted_back : Nat
  first_low : Nat
  first_back : Nat
  second_low : Nat
  second_back : Nat
deriving DecidableEq

structure BridgeColumn where
  incoming : Nat
  source : Nat
  middle : Nat
  emitted : Nat
  first : Nat
  second : Nat
  final : Nat
deriving DecidableEq

def BridgeCutBounded (s : BridgeCut) : Prop :=
  s.previous_incoming ≤ 18 ∧ s.previous_middle ≤ 18 ∧
  s.incoming_low ≤ 1 ∧ s.incoming_back ≤ 1 ∧
  s.source_low ≤ 1 ∧ s.source_back ≤ 1 ∧
  s.middle_low ≤ 1 ∧ s.middle_back ≤ 1 ∧
  s.emitted_low ≤ 1 ∧ s.emitted_back ≤ 1 ∧
  s.first_low ≤ 1 ∧ s.first_back ≤ 1 ∧
  s.second_low ≤ 1 ∧ s.second_back ≤ 1

def BridgeColumnBounded (v : BridgeColumn) : Prop :=
  v.incoming ≤ 18 ∧ v.source ≤ 18 ∧ v.middle ≤ 18 ∧
  v.emitted ≤ 18 ∧ v.first ≤ 18 ∧ v.second ≤ 18 ∧ v.final ≤ 9

/-- All six actual incoming/reflected carry pairs and all six joins.
There are 19^2*2^12 possible bounded cut tuples. No enumeration or
reachability computation is used by this definition. -/
def BridgeRelation (s t : BridgeCut) (v : BridgeColumn) : Prop :=
  BridgeCutBounded s ∧ BridgeCutBounded t ∧ BridgeColumnBounded v ∧
  t.previous_incoming = v.incoming ∧ t.previous_middle = v.middle ∧
  t.incoming_low = (v.incoming + s.incoming_low) / 10 ∧
  s.incoming_back = (v.incoming + t.incoming_back) / 10 ∧
  t.source_low = (v.source + s.source_low) / 10 ∧
  s.source_back = (v.source + t.source_back) / 10 ∧
  t.middle_low = (v.middle + s.middle_low) / 10 ∧
  s.middle_back = (v.middle + t.middle_back) / 10 ∧
  t.emitted_low = (v.emitted + s.emitted_low) / 10 ∧
  s.emitted_back = (v.emitted + t.emitted_back) / 10 ∧
  t.first_low = (v.first + s.first_low) / 10 ∧
  s.first_back = (v.first + t.first_back) / 10 ∧
  t.second_low = (v.second + s.second_low) / 10 ∧
  s.second_back = (v.second + t.second_back) / 10 ∧
  v.source + 10 * (t.incoming_low +
      (s.previous_incoming + s.incoming_back) / 10) =
    v.incoming + s.previous_incoming + s.incoming_low + s.incoming_back ∧
  v.middle + 10 * (t.source_low + s.source_back) =
    2 * v.source + s.source_low + t.source_back ∧
  v.emitted + 10 * (t.middle_low +
      (s.previous_middle + s.middle_back) / 10) =
    v.middle + s.previous_middle + s.middle_low + s.middle_back ∧
  v.first + 10 * (t.emitted_low + s.emitted_back) =
    2 * v.emitted + s.emitted_low + t.emitted_back ∧
  v.second + 10 * (t.first_low + s.first_back) =
    2 * v.first + s.first_low + t.first_back ∧
  v.final + 10 * (t.second_low + s.second_back) =
    2 * v.second + s.second_low + t.second_back

def sameBridgeCut (A B G E : Nat → Nat) (V U i : Nat) : BridgeCut where
  previous_incoming := A (i - 1)
  previous_middle := G (i - 1)
  incoming_low := carry A i
  incoming_back := backCarry A V i
  source_low := carry B i
  source_back := backCarry B U i
  middle_low := carry G i
  middle_back := backCarry G U i
  emitted_low := carry E i
  emitted_back := backCarry E (U + 1) i
  first_low := carry (row1 E (U + 1)) i
  first_back := backCarry (row1 E (U + 1)) (U + 1) i
  second_low := carry (row2 E (U + 1)) i
  second_back := backCarry (row2 E (U + 1)) (U + 1) i

def sameBridgeColumn (A B G E : Nat → Nat) (U i : Nat) : BridgeColumn where
  incoming := A i
  source := B i
  middle := G i
  emitted := E i
  first := row1 E (U + 1) i
  second := row2 E (U + 1) i
  final := row3 E (U + 1) i

def BridgePath (cuts : Nat → BridgeCut) (columns : Nat → BridgeColumn) : Nat → Prop
  | 0 => True
  | n + 1 => BridgePath cuts columns n ∧ BridgeRelation (cuts n) (cuts (n + 1)) (columns n)

private theorem bridge_rows_admissible (E : Nat → Nat) (L : Nat)
    (hC : LowWordContext E L) :
    Admissible L (row1 E L) ∧ Admissible L (row2 E L) := by
  have hF : Admissible L (row1 E L) := by
    simpa only [row1, nextWidth, hC.source_nongrowing, if_true] using
      NormalizationBridge.admissible_next E L hC.admissible
  have hH : Admissible L (row2 E L) := by
    simpa only [row2, nextWidth, hC.first_nongrowing, if_true] using
      NormalizationBridge.admissible_next (row1 E L) L hF
  exact ⟨hF, hH⟩

private theorem same_bridge_cut_bounded
    (A B G E : Nat → Nat) (V U i : Nat)
    (hC : CoupledRows A B G E V U) (hi0 : 0 < i) (hi : i ≤ V) :
    BridgeCutBounded (sameBridgeCut A B G E V U i) := by
  have hWidth := hC.width
  have hRows := bridge_rows_admissible E (U + 1) hC.final_low
  refine ⟨hC.incoming_admissible.2.2.1 (i - 1) (by omega),
    hC.outgoing.middle_admissible.2.2.1 (i - 1) (by omega),
    carry_bounded A V hC.incoming_admissible.2.2.1 i hi,
    backCarry_bounded A V i hC.incoming_admissible.2.2.1,
    carry_bounded B U hC.outgoing.source_admissible.2.2.1 i (by omega),
    backCarry_bounded B U i hC.outgoing.source_admissible.2.2.1,
    carry_bounded G U hC.outgoing.middle_admissible.2.2.1 i (by omega),
    backCarry_bounded G U i hC.outgoing.middle_admissible.2.2.1,
    carry_bounded E (U + 1) hC.final_low.admissible.2.2.1 i (by omega),
    backCarry_bounded E (U + 1) i hC.final_low.admissible.2.2.1,
    carry_bounded (row1 E (U + 1)) (U + 1) hRows.1.2.2.1 i (by omega),
    backCarry_bounded (row1 E (U + 1)) (U + 1) i hRows.1.2.2.1,
    carry_bounded (row2 E (U + 1)) (U + 1) hRows.2.2.2.1 i (by omega),
    backCarry_bounded (row2 E (U + 1)) (U + 1) i hRows.2.2.2.1⟩

/-- Every physical interior column has this exact finite relation.
The true reflected ports are retained, not guessed from the low ports. -/
theorem same_bridge_relation
    (A B G E : Nat → Nat) (V U i : Nat)
    (hC : CoupledRows A B G E V U) (hi0 : 0 < i) (hi : i < V) :
    BridgeRelation (sameBridgeCut A B G E V U i)
      (sameBridgeCut A B G E V U (i + 1)) (sameBridgeColumn A B G E U i) := by
  have hWidth := hC.width
  have hRows := bridge_rows_admissible E (U + 1) hC.final_low
  have hI : i + 1 - 1 = i := by omega
  have hP : i - 1 + 1 = i := by omega
  have aBack := progress_backward A V i hC.incoming_admissible hi
  have bBack := progress_backward B U i hC.outgoing.source_admissible (by omega)
  have gBack := progress_backward G U i hC.outgoing.middle_admissible (by omega)
  have eBack := progress_backward E (U + 1) i hC.final_low.admissible (by omega)
  have fBack := progress_backward (row1 E (U + 1)) (U + 1) i hRows.1 (by omega)
  have hBack := progress_backward (row2 E (U + 1)) (U + 1) i hRows.2 (by omega)
  have aPrevious := progress_backward A V (i - 1) hC.incoming_admissible (by omega)
  have gPrevious := progress_backward G U (i - 1) hC.outgoing.middle_admissible (by omega)
  simp only [hP] at aPrevious gPrevious
  have hMap : ∀ k, k < V + 1 → nextColumns A V k = B k := by
    intro k hk
    exact hC.incoming_columns k (by omega)
  have aJoin := progress_grow A B V i hC.incoming_admissible
    hC.incoming_growing hMap hi0 hi
  rw [aPrevious] at aJoin
  have bJoin := progress_ng B U i hC.outgoing.source_admissible (by omega)
    hC.outgoing.source_nongrowing
  rw [hC.outgoing.source_columns i (by omega)] at bJoin
  have gJoin := progress_grow G E U i hC.outgoing.middle_admissible
    hC.outgoing.middle_growing hC.outgoing.middle_columns hi0 (by omega)
  rw [gPrevious] at gJoin
  have eJoin := progress_ng E (U + 1) i hC.final_low.admissible
    (by omega) hC.final_low.source_nongrowing
  have fJoin := progress_ng (row1 E (U + 1)) (U + 1) i hRows.1
    (by omega) hC.final_low.first_nongrowing
  have hJoin := progress_ng (row2 E (U + 1)) (U + 1) i hRows.2
    (by omega) hC.final_low.second_nongrowing
  refine ⟨same_bridge_cut_bounded A B G E V U i hC hi0 (by omega),
    same_bridge_cut_bounded A B G E V U (i + 1) hC (by omega) (by omega),
    ?_, ?_, ?_, rfl, aBack, rfl, bBack, rfl, gBack,
    rfl, eBack, rfl, fBack, rfl, hBack, aJoin, bJoin, gJoin, eJoin, fJoin, hJoin⟩
  · exact ⟨hC.incoming_admissible.2.2.1 i hi,
      hC.outgoing.source_admissible.2.2.1 i (by omega),
      hC.outgoing.middle_admissible.2.2.1 i (by omega),
      hC.final_low.admissible.2.2.1 i (by omega),
      hRows.1.2.2.1 i (by omega), hRows.2.2.2.1 i (by omega),
      hC.final_low.whole_low i (by omega)⟩
  · change A (i + 1 - 1) = A i
    rw [hI]
  · change G (i + 1 - 1) = G i
    rw [hI]

/-- The same relation covers every finite bridge length by induction.
Only the width-valid interval is supplied; no reset or later-k order
is inferred. -/
theorem same_bridge_path
    (A B G E : Nat → Nat) (V U a n : Nat)
    (hC : CoupledRows A B G E V U) (ha0 : 0 < a) (hRoom : a + n ≤ V) :
    BridgePath (fun k => sameBridgeCut A B G E V U (a + k))
      (fun k => sameBridgeColumn A B G E U (a + k)) n := by
  revert hRoom
  induction n with
  | zero =>
      intro _hRoom
      trivial
  | succ n ih =>
      intro hRoom
      refine ⟨ih (by omega), ?_⟩
      have h := same_bridge_relation A B G E V U (a + n) hC (by omega) (by omega)
      simpa only [Nat.add_assoc] using h

/-- A compatible local stationary cell. Its six pairs of emitted digits
are2/2,4/4,8/8,7/7,5/5,1/1. This is not a complete reflected word. -/
def stationaryBridgeCut : BridgeCut :=
  ⟨2, 8, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1⟩

def stationaryBridgeColumn : BridgeColumn :=
  ⟨2, 4, 8, 16, 14, 10, 2⟩

theorem stationary_bridge_relation :
    BridgeRelation stationaryBridgeCut stationaryBridgeCut stationaryBridgeColumn := by
  unfold BridgeRelation BridgeCutBounded BridgeColumnBounded
    stationaryBridgeCut stationaryBridgeColumn <;> decide

theorem stationary_bridge_paths (n : Nat) :
    BridgePath (fun _ => stationaryBridgeCut) (fun _ => stationaryBridgeColumn) n := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih, stationary_bridge_relation⟩

/-- A strict rank on every positive-middle edge of this bounded local relation is
impossible. A rank restricted to genuinely reachable SAME-frame cuts
is a separate, unresolved obligation. -/
theorem no_positive_bridge_strict_rank (rank : BridgeCut → Nat) :
    ¬ (∀ s t v, BridgeRelation s t v → 0 < v.middle → rank t < rank s) := by
  intro h
  have bad := h stationaryBridgeCut stationaryBridgeCut
    stationaryBridgeColumn stationary_bridge_relation
    (by unfold stationaryBridgeColumn <;> decide)
  omega


def DoubleZeroSourceModes (B : Nat → Nat) (U b : Nat) : Prop :=
  (B b = 0 ∧ B (b + 1) = 0 ∧
    carry B b = 0 ∧ backCarry B U b = 0 ∧
    carry B (b + 1) = 0 ∧ backCarry B U (b + 1) = 0) ∨
  (B b = 9 ∧ B (b + 1) = 9 ∧
    carry B b = 1 ∧ backCarry B U b = 1 ∧
    carry B (b + 1) = 1 ∧ backCarry B U (b + 1) = 1)

/-- The terminal double zero of any bridge has exactly these two
source alternatives. This is the existing Foundation zero-interval
law with all actual endpoint carries exposed. -/
theorem same_double_zero_modes
    (B G : Nat → Nat) (U b : Nat)
    (hB : Admissible U B) (hNG : carry B U = 0)
    (hMap : ∀ i, i < U → nextColumns B U i = G i)
    (hRoom : b + 1 < U) (hZero : G b = 0 ∧ G (b + 1) = 0) :
    DoubleZeroSourceModes B U b := by
  have hBand : ∀ i, b ≤ i → i < b + 2 → G i = 0 := by
    intro i hbi hib
    by_cases heq : i = b
    · simpa only [heq] using hZero.1
    · have heq : i = b + 1 := by omega
      simpa only [heq] using hZero.2
  have hModes := nongrowing_zero_run_modes B G U b 2 hB hNG hMap
    (by omega) (by omega) hBand
  have hImage : nextColumns B U b = 0 := by
    rw [hMap b (by omega), hZero.1]
  have hDigits := next_zero_no_overflow B U b hNG hImage
  rcases hModes with h0 | h9
  · have hB0 := h0 b (by omega) (by omega)
    have hB1 := h0 (b + 1) (by omega) (by omega)
    have hc := zero_column_carries B U b hB (by omega) hB0 hDigits.1 hDigits.2
    exact Or.inl ⟨hB0, hB1, hc.1, hc.2.2.1, hc.2.1, hc.2.2.2⟩
  · have hB0 := h9 b (by omega) (by omega)
    have hB1 := h9 (b + 1) (by omega) (by omega)
    have hlo := carry_bounded B U hB.2.2.1 b (by omega)
    have hln := carry_bounded B U hB.2.2.1 (b + 1) (by omega)
    have hbi := backCarry_bounded B U b hB.2.2.1
    have hbn := backCarry_bounded B U (b + 1) hB.2.2.1
    have he := column_equation B b
    have hb := back_column_equation B U b hB.2.2.2.1 (by omega)
    have hLowZero := hDigits.1
    have hHighZero := hDigits.2
    exact Or.inr ⟨hB0, hB1, by omega, by omega, by omega, by omega⟩

def PostZeroBridgeReport (A B G E : Nat → Nat) (V U a r : Nat) : Prop :=
  2 ≤ r ∧
  G a = 0 ∧ carry B (a + 1) = 1 ∧ backCarry B U (a + 1) = 0 ∧
  carry G (a + 1) = 0 ∧ carry E (a + 1) = 1 ∧
  ((A a = 1 ∧ carry A (a + 1) = 0) ∨
    (A a = 10 ∧ carry A (a + 1) = 1)) ∧
  BridgePath
    (fun k => sameBridgeCut A B G E V U (a + 1 + k))
    (fun k => sameBridgeColumn A B G E U (a + 1 + k)) (r + 1) ∧
  (∀ k, 0 < k → k ≤ r → 0 < G (a + k)) ∧
  DoubleZeroSourceModes B U (a + r + 1)

/-- Arbitrary bridge length, unchanged incoming record, actual endpoints.
The positive interval and its two terminal zeros specify the interval
being considered; no occurrence or order relative to old k is assumed. -/
theorem same_post_zero_bridge
    (Q Z Y A B G E : Nat → Nat) (K U i r : Nat)
    (hC : CoupledRows A B G E (K + 1) U) (hi : i + 5 < K)
    (hOld : LargeEightZeroSmallPorts Q Z Y A B G E K U i)
    (hBNine : B (i + 5) = 9) (hGZero : G (i + 6) = 0)
    (hr : 2 ≤ r) (hRoom : i + 8 + r < U)
    (hPositive : ∀ k, 0 < k → k ≤ r → 0 < G (i + 6 + k))
    (hExit : G (i + 7 + r) = 0 ∧ G (i + 8 + r) = 0) :
    PostZeroBridgeReport A B G E (K + 1) U (i + 6) r := by
  have hWidth := hC.width
  have hProgress := large_eight_zero_run_progress Q Z Y A B G E K U i hC hi hOld
  have hEntry := hProgress.transient hBNine hGZero
  have hState := retained_zero_incoming_state Q Z Y A B G E K U i
    hC hi hOld hBNine hGZero
  have hSmall := hOld.nine_case hBNine
  have hECurrent : E (i + 6) = 9 := by
    have h := hSmall.2.2.1
    omega
  have hGLow : carry G (i + 7) = 0 := by
    have hb := carry_bounded G U hC.outgoing.middle_admissible.2.2.1
      (i + 6) (by omega)
    have h : carry G (i + 6 + 1) = 0 := by
      change (G (i + 6) + carry G (i + 6)) / 10 = 0
      rw [hGZero]
      omega
    simpa only [Nat.add_assoc] using h
  have hELow : carry E (i + 7) = 1 := by
    have he := hSmall.1.1
    have h : carry E (i + 6 + 1) = 1 := by
      change (E (i + 6) + carry E (i + 6)) / 10 = 1
      simp only [hECurrent, he, Nat.reduceAdd, Nat.reduceDiv]
    simpa only [Nat.add_assoc] using h
  have hStart :
      (A (i + 6) = 1 ∧ carry A (i + 7) = 0) ∨
      (A (i + 6) = 10 ∧ carry A (i + 7) = 1) := by
    rcases hState with h | h
    · exact Or.inl ⟨h.1, h.2.1⟩
    · exact Or.inr ⟨h.1, h.2.1⟩
  have hPath := same_bridge_path A B G E (K + 1) U (i + 7) (r + 1)
    hC (by omega) (by omega)
  have hEnd := same_double_zero_modes B G U (i + 7 + r)
    hC.outgoing.source_admissible hC.outgoing.source_nongrowing
    hC.outgoing.source_columns (by omega) (by
      have hIndex : i + 7 + r + 1 = i + 8 + r := by omega
      simpa only [hIndex] using hExit)
  refine ⟨hr, hGZero, ?_, ?_, ?_, ?_, ?_, ?_, hPositive, ?_⟩
  · simpa only [Nat.add_assoc] using hEntry.2.1
  · simpa only [Nat.add_assoc] using hEntry.2.2.1
  · simpa only [Nat.add_assoc] using hGLow
  · simpa only [Nat.add_assoc] using hELow
  · simpa only [Nat.add_assoc] using hStart
  · simpa only [Nat.add_assoc] using hPath
  · have hIndex : i + 6 + r + 1 = i + 7 + r := by omega
    simpa only [hIndex] using hEnd

#print axioms same_bridge_relation
#print axioms same_bridge_path
#print axioms stationary_bridge_relation
#print axioms stationary_bridge_paths
#print axioms no_positive_bridge_strict_rank
#print axioms same_double_zero_modes
#print axioms same_post_zero_bridge
#print axioms BridgeCut
#print axioms BridgeColumn
#print axioms BridgeCutBounded
#print axioms BridgeColumnBounded
#print axioms BridgeRelation
#print axioms sameBridgeCut
#print axioms sameBridgeColumn
#print axioms BridgePath
#print axioms stationaryBridgeCut
#print axioms stationaryBridgeColumn
#print axioms DoubleZeroSourceModes
#print axioms PostZeroBridgeReport



/-- A local four-cell ancestral cycle above the stationary bridge.
The Q/Z/Y coefficients are7/14/10, with true low/back pairs00/11/11.
The parameters are the four varying P ports. This records quotient
equations only; it does not assert complete canonical rows or growth
at either finite-word endpoint. -/
def StationaryUpstreamCell (p pl pb pln pbn : Nat) : Prop :=
  p ≤ 18 ∧ pl ≤ 1 ∧ pb ≤ 1 ∧ pln ≤ 1 ∧ pbn ≤ 1 ∧
  pln = (p + pl) / 10 ∧ pb = (p + pbn) / 10 ∧
  7 + 10 * (pln + pb) = 2 * p + pl + pbn ∧
  (0 : Nat) = (7 + 0) / 10 ∧
  (1 : Nat) = (14 + 1) / 10 ∧
  (1 : Nat) = (10 + 1) / 10 ∧
  (14 : Nat) + 10 * (0 + (7 + 0) / 10) = 7 + 7 + 0 + 0 ∧
  (10 : Nat) + 10 * (1 + 1) = 2 * 14 + 1 + 1 ∧
  (2 : Nat) + 10 * (1 + 1) = 2 * 10 + 1 + 1

theorem stationary_upstream_four_cycle :
    StationaryUpstreamCell 13 0 1 1 1 ∧
    StationaryUpstreamCell 13 1 1 1 0 ∧
    StationaryUpstreamCell 3 1 0 0 0 ∧
    StationaryUpstreamCell 3 0 0 0 1 := by
  unfold StationaryUpstreamCell <;> decide

#print axioms StationaryUpstreamCell
#print axioms stationary_upstream_four_cycle

end Direct196Nongrowth.KFourUnitFourZeroRunBarrier
