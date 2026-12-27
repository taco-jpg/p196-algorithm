import P196.Direct196Nongrowth.GroupThreeBackZeroFuture
import P196.Direct196Nongrowth.GroupThreeFOneAZeroFuture
import P196.Direct196Nongrowth.GroupThreeBackOneAOneFuture
import P196.Direct196Nongrowth.CurrentSixZeroDepartureThirdPrefix
import P196.Direct196Nongrowth.Actual

/-!
SOURCE_ONLY_UNCOMPILED. Exhaustive actual reflected-carry split for the literal thirteen-column F prefix. Each branch forces a forbidden S column and three following nongrowth clocks. Actual196 transport excludes the future palindrome; the SAME long-nine stop must be below13. No selected frame, realized interior, or late-time premise is introduced.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
open Direct196Nongrowth
namespace P196.Direct196Nongrowth.GroupThreeLongNineExclusion

private theorem q_prefix_three_zeros
    (f : Nat → Nat) (L : Nat) (hRoom : 6 ≤ L + 3)
    (hQWidth : (iterPairs f L 6).1 = L + 3)
    (hQa : Admissible (L + 3) (iterPairs f L 6).2)
    (hQp : [(iterPairs f L 6).2 0, (iterPairs f L 6).2 1,
      (iterPairs f L 6).2 2, (iterPairs f L 6).2 3,
      (iterPairs f L 6).2 4, (iterPairs f L 6).2 5] = [11,2,7,16,17,15]) :
    let v := (iterPairs f L 7).2
    carry v (L + 4) = 0 ∧
    carry (nextColumns v (L + 4)) (L + 4) = 0 ∧
    carry (nextColumns (nextColumns v (L + 4)) (L + 4)) (L + 4) = 0 := by
  let q := (iterPairs f L 6).2
  let v := (iterPairs f L 7).2
  have hvNext : v = nextColumns q (L + 3) := by
    change nextColumns q (iterPairs f L 6).1 = nextColumns q (L + 3)
    rw [hQWidth]
  have hCascade :=
    CurrentSixZeroDepartureThirdPrefix.physical_q1127161715_forward_cascade
      q (L + 3) hQa hRoom hQp
  refine ⟨?_, ?_, ?_⟩
  · rw [hvNext]
    exact hCascade.2.2.2.1
  · rw [hvNext]
    exact hCascade.2.2.2.2.2.2.1
  · rw [hvNext]
    exact hCascade.2.2.2.2.2.2.2.2.2.1

theorem long_nine_prefix_seventh_forbidden
    (f : Nat → Nat) (L : Nat) (hf : Admissible L f) (hRoom : 13 ≤ L)
    (hPrefix : [f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9,f 10,f 11,f 12] =
      [18,16,13,5,17,6,9,9,9,9,9,9,9]) :
    let v := (iterPairs f L 7).2
    (iterPairs f L 7).1 = L + 4 ∧
    carry v (L + 4) = 0 ∧
    carry (nextColumns v (L + 4)) (L + 4) = 0 ∧
    carry (nextColumns (nextColumns v (L + 4)) (L + 4)) (L + 4) = 0 ∧
    ∃ i, i < L + 4 ∧ (v i = 3 ∨ v i = 8 ∨ v i = 13 ∨ v i = 18) := by
  by_cases hFZero : backCarry f L 6 = 0
  · obtain ⟨_hFGrow, _hAGrow, _hEGrow, _hDNg, _hUNg, _hRNg, _hQGrow,
        hSame, _hSAdm, hZero, hOneZero, hTwoZero, hFive, _hSix,
        _hQp, _hSp, _hTp, _hWp, _hR8, _hR8Bound⟩ :=
      GroupThreeBackZeroFuture.six_back_zero_forces_fifth_thirteen
        f L hf hRoom hPrefix hFZero
    rw [hSame]
    refine ⟨rfl, hZero, hOneZero, hTwoZero, ⟨5, by omega, ?_⟩⟩
    exact Or.inr (Or.inr (Or.inl hFive))
  · have hFBit : backCarry f L 6 ≤ 1 :=
      carry_bounded f L hf.2.2.1 (L - 6) (Nat.sub_le _ _)
    have hFOne : backCarry f L 6 = 1 := by omega
    have hOuter : f 0 = 18 := by
      have he := congrArg (fun xs : List Nat => xs[0]?.getD 0) hPrefix
      exact he
    have hFour : f 4 = 17 := by
      have he := congrArg (fun xs : List Nat => xs[4]?.getD 0) hPrefix
      exact he
    have hGrow : carry f L = 1 :=
      OverflowNormalizationNine.outer_large_overflow f L hf (by omega)
    have hwF : nextWidth f L = L + 1 := by
      unfold nextWidth
      exact if_neg (by omega)
    let a := nextColumns f L
    have hAa : Admissible (L + 1) a := by
      have he := NormalizationBridge.admissible_next f L hf
      rw [hwF] at he
      exact he
    by_cases hAZero : backCarry a (L + 1) 7 = 0
    · have hGeneric : [f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9,f 10,f 11,f 12] =
          [18,16,13,5,f 4,6,9,9,9,9,9,9,9] := by
        simpa only [hFour] using hPrefix
      obtain ⟨_hUw, _hUa, _hUp, _hUlo, _hUhi, hQw, hQa, hQp7, hSw, hSix⟩ :=
        GroupThreeFOneAZeroFuture.f_back_one_a_back_zero_future
          f L hf hRoom hGeneric (Or.inr hFour) hFOne hAZero
      have hQp : [(iterPairs f L 6).2 0, (iterPairs f L 6).2 1,
          (iterPairs f L 6).2 2, (iterPairs f L 6).2 3,
          (iterPairs f L 6).2 4, (iterPairs f L 6).2 5] = [11,2,7,16,17,15] :=
        congrArg (fun xs : List Nat => xs.take 6) hQp7
      obtain ⟨hZero, hOneZero, hTwoZero⟩ :=
        q_prefix_three_zeros f L (by omega) hQw hQa hQp
      refine ⟨hSw, hZero, hOneZero, hTwoZero, ⟨6, by omega, ?_⟩⟩
      exact Or.inr (Or.inr (Or.inl hSix))
    · have hABit : backCarry a (L + 1) 7 ≤ 1 :=
        carry_bounded a (L + 1) hAa.2.2.1 ((L + 1) - 7) (Nat.sub_le _ _)
      have hAOne : backCarry a (L + 1) 7 = 1 := by omega
      obtain ⟨hQw, hQa, hQp, hSw, hNine⟩ :=
        GroupThreeBackOneAOneFuture.six_back_one_a_back_one_forces_ninth_three
          f L hf hRoom hPrefix hFOne hAOne
      obtain ⟨hZero, hOneZero, hTwoZero⟩ :=
        q_prefix_three_zeros f L (by omega) hQw hQa hQp
      exact ⟨hSw, hZero, hOneZero, hTwoZero, ⟨9, by omega, Or.inl hNine⟩⟩

private theorem nongrowing_columns_congr
    (q r : Nat → Nat) (N : Nat)
    (h : ∀ i, i<N → q i=r i)
    (hq : carry q N=0) (hr : carry r N=0) :
    ∀ i, i<N → nextColumns q N i=nextColumns r N i := by
  intro i hi
  have hMirror : N-1-i<N := by omega
  simpa only [nextColumns, hq, hr, if_true, columnSum, reflected] using
    congrArg₂ (fun a b : Nat => a+b)
      (output_congr_upto q r N h i hi)
      (output_congr_upto q r N h (N-1-i) hMirror)

theorem actual_long_nine_prefix_impossible
    (t W : Nat) (f : Nat → Nat) (ht : 3 ≤ t)
    (hf : Canonical (orbit 196 (t - 3)) f W) (hRoom : 13 ≤ W)
    (hPrefix : [columnSum f W 0,columnSum f W 1,columnSum f W 2,
      columnSum f W 3,columnSum f W 4,columnSum f W 5,columnSum f W 6,
      columnSum f W 7,columnSum f W 8,columnSum f W 9,columnSum f W 10,
      columnSum f W 11,columnSum f W 12] = [18,16,13,5,17,6,9,9,9,9,9,9,9]) :
    ¬ Palindrome (orbit 196 (t + 7)) := by
  intro hPal
  have hAdm := NormalizationBridge.canonical_admissible
    (orbit 196 (t - 3)) f W hf
  have hGen := long_nine_prefix_seventh_forbidden
    (columnSum f W) W hAdm hRoom hPrefix
  let v := (iterPairs (columnSum f W) W 7).2
  have hvZero : carry v (W + 4) = 0 := hGen.2.1
  have hvOneZero : carry (nextColumns v (W + 4)) (W + 4) = 0 :=
    hGen.2.2.1
  have hvTwoZero :
      carry (nextColumns (nextColumns v (W + 4)) (W + 4)) (W + 4) = 0 :=
    hGen.2.2.2.1
  obtain ⟨s, hs, hRep⟩ := iterPairs_representation
    (orbit 196 (t-3)) f (columnSum f W) W 7 hf (fun _ _ => rfl)
  rw [hGen.1] at hs hRep
  have hTime : t-3+7=t+4 := by omega
  have hsAt : Canonical (orbit 196 (t+4)) s (W+4) := by
    have h := hs
    rw [← LychrelCertificates.orbit_add, hTime] at h
    exact h
  have hFinite : ∀ i, i<W+4 → columnSum s (W+4) i=v i := by
    intro i hi
    exact hRep i hi
  have hsZero : carry (columnSum s (W+4)) (W+4)=0 :=
    (carry_congr_upto (columnSum s (W+4)) v (W+4) hFinite
      (W+4) (Nat.le_refl _)).trans hvZero
  have hFiniteOne := nongrowing_columns_congr
    (columnSum s (W+4)) v (W+4) hFinite hsZero hvZero
  have hsOneZero :
      carry (nextColumns (columnSum s (W+4)) (W+4)) (W+4)=0 :=
    (carry_congr_upto
      (nextColumns (columnSum s (W+4)) (W+4))
      (nextColumns v (W+4)) (W+4) hFiniteOne
      (W+4) (Nat.le_refl _)).trans hvOneZero
  have hFiniteTwo := nongrowing_columns_congr
    (nextColumns (columnSum s (W+4)) (W+4))
    (nextColumns v (W+4)) (W+4) hFiniteOne hsOneZero hvOneZero
  have hsTwoZero :
      carry (nextColumns
        (nextColumns (columnSum s (W+4)) (W+4)) (W+4)) (W+4)=0 :=
    (carry_congr_upto
      (nextColumns (nextColumns (columnSum s (W+4)) (W+4)) (W+4))
      (nextColumns (nextColumns v (W+4)) (W+4)) (W+4) hFiniteTwo
      (W+4) (Nat.le_refl _)).trans hvTwoZero
  obtain ⟨i, hi, hBadValue⟩ := hGen.2.2.2.2
  have hBad : ∃ i, i < W + 4 ∧
      (columnSum s (W + 4) i = 3 ∨ columnSum s (W + 4) i = 8 ∨
       columnSum s (W + 4) i = 13 ∨ columnSum s (W + 4) i = 18) := by
    refine ⟨i, hi, ?_⟩
    rw [hFinite i hi]
    exact hBadValue
  have hNo := Direct196Nongrowth.Actual.three_nongrowth_forbidden_impossible
    (t + 4) (W + 4) s hsAt hsZero hsOneZero hsTwoZero hBad
  exact hNo hPal

theorem actual_precenter_six_palindrome_cut_lt_thirteen
    (t W cut : Nat) (f : Nat → Nat)
    (ht : 3 ≤ t) (hf : Canonical (orbit 196 (t - 3)) f W)
    (hRoom : 2 * cut < W)
    (h0 : columnSum f W 0 = 18) (h1 : columnSum f W 1 = 16)
    (h2 : columnSum f W 2 = 13) (h3 : columnSum f W 3 = 5)
    (h4 : columnSum f W 4 = 17) (h5 : columnSum f W 5 = 6)
    (hNine : ∀ i, 6 ≤ i → i < cut → columnSum f W i = 9)
    (hPal : Palindrome (orbit 196 (t + 7))) :
    cut < 13 := by
  apply Classical.byContradiction
  intro hNot
  have hCut : 13 ≤ cut := by omega
  have h6 : columnSum f W 6 = 9 := hNine 6 (by omega) (by omega)
  have h7 : columnSum f W 7 = 9 := hNine 7 (by omega) (by omega)
  have h8 : columnSum f W 8 = 9 := hNine 8 (by omega) (by omega)
  have h9 : columnSum f W 9 = 9 := hNine 9 (by omega) (by omega)
  have h10 : columnSum f W 10 = 9 := hNine 10 (by omega) (by omega)
  have h11 : columnSum f W 11 = 9 := hNine 11 (by omega) (by omega)
  have h12 : columnSum f W 12 = 9 := hNine 12 (by omega) (by omega)
  have hPrefix : [columnSum f W 0,columnSum f W 1,columnSum f W 2,
      columnSum f W 3,columnSum f W 4,columnSum f W 5,columnSum f W 6,
      columnSum f W 7,columnSum f W 8,columnSum f W 9,columnSum f W 10,
      columnSum f W 11,columnSum f W 12] = [18,16,13,5,17,6,9,9,9,9,9,9,9] := by
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
  exact actual_long_nine_prefix_impossible t W f ht hf (by omega) hPrefix hPal

#print axioms long_nine_prefix_seventh_forbidden
#print axioms actual_long_nine_prefix_impossible
#print axioms actual_precenter_six_palindrome_cut_lt_thirteen
end P196.Direct196Nongrowth.GroupThreeLongNineExclusion
