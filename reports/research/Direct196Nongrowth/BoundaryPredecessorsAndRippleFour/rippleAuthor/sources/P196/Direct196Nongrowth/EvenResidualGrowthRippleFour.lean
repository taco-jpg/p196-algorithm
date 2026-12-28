import P196.Direct196Nongrowth.NongrowingFourRippleIsolation
import P196.Direct196Nongrowth.EvenResidualGrowthImage

/-! SOURCE_ONLY_UNCOMPILED. Retain the entire SAME growth-image result.
The only possible corrected carry ripple is at return value4 with following
original reflected carry0, still requiring its full zero-inlet nine-prefix.
No additional caller, actual guard or old three-nongrowth reset is used. -/
namespace P196.Direct196Nongrowth.EvenResidualGrowthRippleFour

open DecimalDigits FoldedDecimal
open P196.Direct196Nongrowth.UniformEvenResidual
open P196.Direct196Nongrowth.CorrectedGrowthImage
open P196.Direct196Nongrowth.CorrectedSecondClock
open P196.Direct196Nongrowth.EvenResidualGrowthImage
open P196.Direct196Nongrowth.NongrowingFourRippleIsolation
open Direct196Nongrowth.K3NotNineFifteenIncomingLower
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem even_residual_growth_ripple_four
    (a u : Nat → Nat) (N j r : Nat)
    (hu : Admissible (N + 1) u) (hUZero : carry u (N + 1) = 0)
    (hEven : EvenResidual a u N j r)
    (hCrop : CroppedNongrowingOutput a u N r) :
    ((EvenResidual a u N j r ∧ CroppedNongrowingOutput a u N r ∧
      let M := N - 2 * r
      let v := nextColumns (Crop a r) M
      SecondClockSplit u (nextColumns v (M + 1)) (N + 1) r (M + 1)) ∧
    (let M := N - 2 * r
      let v := nextColumns (Crop a r) M
      let w := nextColumns v (M + 1)
      carry w (M + 1) = 1 →
        GrowthImageTransport (nextColumns u (N + 1)) w (N + 1) r (M + 1) ∧
        CroppedGrowthPhases u w N j r (M + 1))) ∧
    (let M := N - 2 * r
      let v := nextColumns (Crop a r) M
      let w := nextColumns v (M + 1)
      carry w (M + 1) = 1 →
        FourRippleIsolation u w (N + 1) r (M + 1)) := by
  have hParent :=
    EvenResidualGrowthImage.even_residual_growth_image a u N j r
      hu hUZero hEven hCrop
  refine ⟨hParent, ?_⟩
  let M := N - 2 * r
  let v := nextColumns (Crop a r) M
  let w := nextColumns v (M + 1)
  change carry w (M + 1) = 1 →
    FourRippleIsolation u w (N + 1) r (M + 1)
  intro hWGrow
  have hImage :
      GrowthImageTransport (nextColumns u (N + 1)) w
        (N + 1) r (M + 1) := (hParent.2 hWGrow).1
  rcases hEven with
    ⟨_hWhere, hSmall, hLow, _hBack, _hAfterLow, _hPrevious, _hCurrent,
      _hALow, _hABack, _hAfterALow, hRoom, _hResidual⟩
  exact nongrowing_four_ripple_isolation u w (N + 1) r (M + 1)
    hu (by omega) hUZero hLow hSmall hImage

#print axioms even_residual_growth_ripple_four
end P196.Direct196Nongrowth.EvenResidualGrowthRippleFour
