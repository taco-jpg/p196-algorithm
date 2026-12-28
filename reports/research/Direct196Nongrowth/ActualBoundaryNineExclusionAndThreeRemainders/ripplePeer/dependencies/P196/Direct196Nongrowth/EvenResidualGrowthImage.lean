import P196.Direct196Nongrowth.CorrectedGrowthImage
import P196.Direct196Nongrowth.EvenResidualSecondClock

/-! SOURCE_ONLY_UNCOMPILED.
Retain the SAME even residual, corrected nongrowing crop output and both
second-clock alternatives. Conditional on second-row growth, transport its
exact image and preserve the three distinct following-clock phases.
Width nonincrease is unconditional; strict decrease is derived when j>=1.
No new guard, original-row clock or universal crop reset is assumed. -/
namespace P196.Direct196Nongrowth.EvenResidualGrowthImage

open DecimalDigits FoldedDecimal
open P196.Direct196Nongrowth.UniformEvenResidual
open P196.Direct196Nongrowth.CorrectedGrowthImage
open P196.Direct196Nongrowth.CorrectedSecondClock
open P196.Direct196Nongrowth.EvenResidualSecondClock
open Direct196Nongrowth.K3NotNineFifteenIncomingLower
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def CroppedGrowthPhases (u w : Nat → Nat) (N j r K : Nat) : Prop :=
  K + 1 ≤ N ∧
  (1 ≤ j → K + 1 < N) ∧
  ((u r = 3 ∧ carry u ((N + 1) - (r + 1)) = 1 ∧
      carry w (K - 1) = 1 ∧ carry w 1 = 0 ∧
      nextColumns w K 0 = 10 ∧ carry (nextColumns w K) (K + 1) = 1) ∨
   (4 ≤ u r ∧ u r ≤ 7 ∧ carry w 1 = 1 ∧
      nextColumns w K 0 + 7 = 2 * u r + carry u ((N + 1) - (r + 1)) ∧
      1 ≤ nextColumns w K 0 ∧ nextColumns w K 0 ≤ 8 ∧
      carry (nextColumns w K) (K + 1) = 0) ∨
   (u r = 8 ∧ carry u ((N + 1) - (r + 1)) = 0 ∧ carry w 1 = 1 ∧
      nextColumns w K 0 = 9 ∧
      carry (nextColumns w K) (K + 1) = carry (nextColumns w K) K))

theorem even_residual_growth_image
    (a u : Nat → Nat) (N j r : Nat)
    (hu : Admissible (N + 1) u) (hUZero : carry u (N + 1) = 0)
    (hEven : EvenResidual a u N j r)
    (hCrop : CroppedNongrowingOutput a u N r) :
    (EvenResidual a u N j r ∧ CroppedNongrowingOutput a u N r ∧
      let M := N - 2 * r
      let v := nextColumns (Crop a r) M
      SecondClockSplit u (nextColumns v (M + 1)) (N + 1) r (M + 1)) ∧
    (let M := N - 2 * r
      let v := nextColumns (Crop a r) M
      let w := nextColumns v (M + 1)
      carry w (M + 1) = 1 →
        GrowthImageTransport (nextColumns u (N + 1)) w (N + 1) r (M + 1) ∧
        CroppedGrowthPhases u w N j r (M + 1)) := by
  have hParent := even_residual_second_clock a u N j r hu hUZero hEven hCrop
  refine ⟨hParent, ?_⟩
  let M := N - 2 * r
  let v := nextColumns (Crop a r) M
  let w := nextColumns v (M + 1)
  change carry w (M + 1) = 1 →
    GrowthImageTransport (nextColumns u (N + 1)) w (N + 1) r (M + 1) ∧
    CroppedGrowthPhases u w N j r (M + 1)
  intro hWGrow
  have hClock : SecondClockSplit u w (N + 1) r (M + 1) := hParent.2.2
  rcases hEven with
    ⟨hWhere, hSmall, _hLow, _hBack, _hAfterLow, _hPrevious, _hCurrent,
      _hALow, _hABack, _hAfterALow, hRoom, _hResidual⟩
  rcases hCrop with ⟨hv, _hShape, _hTransport, hVZero, hNextShape⟩
  have hx : Admissible (N + 1) (nextColumns u (N + 1)) := by
    simpa only [nextWidth, hUZero, if_true] using
      NormalizationBridge.admissible_next u (N + 1) hu
  have hw : Admissible (M + 1) w := by
    simpa only [nextWidth, hVZero, if_true] using
      NormalizationBridge.admissible_next v (M + 1) hv
  have hWidth : (M + 1) + 2 * r = N + 1 := by
    dsimp only [M]
    omega
  have hK : 2 ≤ M + 1 := by
    dsimp only [M]
    omega
  have hGrowth := corrected_growth_image_transport
    (nextColumns u (N + 1)) w (N + 1) r (M + 1)
    hx hw hWidth hK hNextShape hWGrow
  refine ⟨hGrowth, ?_⟩
  have hNonincrease : (M + 1) + 1 ≤ N := by
    dsimp only [M]
    rcases hWhere with hWhere | hWhere <;> omega
  have hDecrease : 1 ≤ j → (M + 1) + 1 < N := by
    intro hj
    dsimp only [M]
    rcases hWhere with hWhere | hWhere <;> omega
  refine ⟨hNonincrease, hDecrease, ?_⟩
  have hz : Admissible ((M + 1) + 1) (nextColumns w (M + 1)) := hGrowth.2.1
  have hOuter := hGrowth.2.2.2.2.1
  have hLast := hGrowth.2.2.2.2.2.1
  have hOuterCurrent :
      nextColumns w (M + 1) 0 + 10 * carry w 1 = w 0 + 1 := by
    have hBoundary : w 0 = nextColumns u (N + 1) r + 1 := hNextShape.1
    omega
  have hFirst : carry w 1 = w 0 / 10 := by
    simp only [carry, Nat.add_zero]
  have hFront := hClock.1
  have hAlphaBit := carry_bounded u (N + 1) hu.2.2.1
    ((N + 1) - (r + 1)) (Nat.sub_le _ _)
  have hFrontBound := hw.2.2.1 0 hw.1
  rcases hClock.2.2.1.mp hWGrow with hHigh | ⟨hThree, hAlpha, hEnd⟩
  · by_cases hEight : u r = 8
    · have hAlphaZero : carry u ((N + 1) - (r + 1)) = 0 := by omega
      have hW18 : w 0 = 18 := by omega
      have hFirstOne : carry w 1 = 1 := by rw [hFirst, hW18]; rfl
      have hZ9 : nextColumns w (M + 1) 0 = 9 := by omega
      have hZEndBit := carry_bounded (nextColumns w (M + 1))
        ((M + 1) + 1) hz.2.2.1 (M + 1) (by omega)
      have hNextClock :
          carry (nextColumns w (M + 1)) ((M + 1) + 1) =
            carry (nextColumns w (M + 1)) (M + 1) := by
        change (nextColumns w (M + 1) (M + 1) +
          carry (nextColumns w (M + 1)) (M + 1)) / 10 =
            carry (nextColumns w (M + 1)) (M + 1)
        rw [hLast, hZ9]
        omega
      exact Or.inr (Or.inr ⟨hEight, hAlphaZero, hFirstOne, hZ9, hNextClock⟩)
    · have hUpper : u r ≤ 7 := by omega
      have hFirstOne : carry w 1 = 1 := by rw [hFirst]; omega
      have hZRelation :
          nextColumns w (M + 1) 0 + 7 =
            2 * u r + carry u ((N + 1) - (r + 1)) := by omega
      have hZLower : 1 ≤ nextColumns w (M + 1) 0 := by omega
      have hZUpper : nextColumns w (M + 1) 0 ≤ 8 := by omega
      have hNextZero := NormalizationBridge.outer_small_no_overflow
        (nextColumns w (M + 1)) ((M + 1) + 1) hz hZUpper
      exact Or.inr (Or.inl
        ⟨hHigh, hUpper, hFirstOne, hZRelation, hZLower, hZUpper, hNextZero⟩)
  · have hW9 : w 0 = 9 := by omega
    have hFirstZero : carry w 1 = 0 := by rw [hFirst, hW9]; rfl
    have hZ10 : nextColumns w (M + 1) 0 = 10 := by omega
    have hNextGrow := OverflowNormalizationNine.outer_large_overflow
      (nextColumns w (M + 1)) ((M + 1) + 1) hz (by omega)
    exact Or.inl ⟨hThree, hAlpha, hEnd, hFirstZero, hZ10, hNextGrow⟩

#print axioms even_residual_growth_image
end P196.Direct196Nongrowth.EvenResidualGrowthImage
