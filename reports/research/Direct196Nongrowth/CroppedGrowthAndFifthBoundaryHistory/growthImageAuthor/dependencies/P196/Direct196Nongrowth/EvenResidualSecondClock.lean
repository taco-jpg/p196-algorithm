import P196.Direct196Nongrowth.CorrectedSecondClock
import P196.Direct196Nongrowth.K3NotNineFifteenIncomingLower

/-! SOURCE_ONLY_UNCOMPILED.
Consume the SAME even residual and its proved nongrowing cropped output.
Exact original provider is source590a4706; the corrected output adapter is01de54.
Both supplied results are retained, with no new guard or crop-orbit claim. -/
namespace P196.Direct196Nongrowth.EvenResidualSecondClock
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Direct196Nongrowth.UniformEvenResidual
open Direct196Nongrowth.K3NotNineFifteenIncomingLower
open P196.Direct196Nongrowth.CorrectedSecondClock
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem even_residual_second_clock
    (a u : Nat → Nat) (N j r : Nat)
    (hu : Admissible (N + 1) u) (hUZero : carry u (N + 1) = 0)
    (hEven : EvenResidual a u N j r)
    (hCrop : CroppedNongrowingOutput a u N r) :
    EvenResidual a u N j r ∧ CroppedNongrowingOutput a u N r ∧
    let M := N - 2 * r
    let v := nextColumns (Crop a r) M
    SecondClockSplit u (nextColumns v (M + 1)) (N + 1) r (M + 1) := by
  refine ⟨hEven, hCrop, ?_⟩
  let M := N - 2 * r
  let v := nextColumns (Crop a r) M
  change SecondClockSplit u (nextColumns v (M + 1)) (N + 1) r (M + 1)
  rcases hEven with ⟨_, hSmall, hLow, _, _, _, _, _, _, _, hRoom, _⟩
  rcases hCrop with ⟨hv, _, _, hVZero, hNextShape⟩
  have hw : Admissible (M + 1) (nextColumns v (M + 1)) := by
    simpa only [nextWidth, hVZero, if_true] using
      NormalizationBridge.admissible_next v (M + 1) hv
  exact corrected_second_clock u (nextColumns v (M + 1)) (N + 1) r (M + 1)
    hu hw (by omega) hUZero hLow hSmall hNextShape.1

#print axioms even_residual_second_clock
end P196.Direct196Nongrowth.EvenResidualSecondClock
