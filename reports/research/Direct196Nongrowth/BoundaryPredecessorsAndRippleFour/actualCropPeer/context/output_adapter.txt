import P196.Direct196Nongrowth.CorrectedCropOutputTransport
import P196.Direct196Nongrowth.UniformEvenResidual

/-! SOURCE_ONLY_UNCOMPILED. This adapter consumes the existing CorrectedResidual.
It does not reprove the predecessor crop or choose the output terminal branch.
Original-row nongrowth and cropped-output nongrowth stay explicit when the
following-row map is requested. -/
namespace P196.Direct196Nongrowth.UniformEvenResidualOutput

open DecimalDigits FoldedDecimal DecimalZeroGap
open P196.Direct196Nongrowth.UniformEvenResidual
open P196.Direct196Nongrowth.CorrectedCropOutputTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem corrected_residual_output_shape
    (p u : Nat → Nat) (N r : Nat)
    (hResidual : CorrectedResidual p u N r) :
    let M := N - 2 * r
    let v := nextColumns (Crop p r) M
    Admissible (M + 1) v ∧ BoundaryCorrected u v r (M + 1) := by
  let M := N - 2 * r
  let v := nextColumns (Crop p r) M
  change 0 < M ∧ M < N ∧ Admissible M (Crop p r) ∧
    carry (Crop p r) M = 1 ∧ v 0 = u r + 1 ∧ v 0 ≠ u r ∧
    (∀ i, 0 < i → i < M → v i = u (r + i)) at hResidual
  obtain ⟨hM, _hSmaller, hCrop, hGrow, hFirst, _hChanged, hInterior⟩ := hResidual
  have hv : Admissible (M + 1) v := by
    have h := NormalizationBridge.admissible_next (Crop p r) M hCrop
    simpa only [nextWidth, hGrow, Nat.one_ne_zero, if_false] using h
  have hLast : v ((M + 1) - 1) = u r + 1 := by
    have hSym := hv.2.2.2.1 0 (by omega)
    simp only [Nat.sub_zero] at hSym
    exact hSym.symm.trans hFirst
  change Admissible (M + 1) v ∧ BoundaryCorrected u v r (M + 1)
  refine ⟨hv, hFirst, hLast, ?_⟩
  intro i hi0 hi
  exact hInterior i hi0 (by omega)

theorem corrected_residual_output_transport
    (p u : Nat → Nat) (N r : Nat)
    (hu : Admissible (N + 1) u)
    (hResidual : CorrectedResidual p u N r)
    (hPorts : carry u r = 1 ∧ backCarry u (N + 1) r = 0 ∧ u r ≤ 8) :
    let M := N - 2 * r
    let v := nextColumns (Crop p r) M
    Admissible (M + 1) v ∧ BoundaryCorrected u v r (M + 1) ∧
      OutputTransport u v (N + 1) r (M + 1) := by
  have hShape := corrected_residual_output_shape p u N r hResidual
  have hPositive : 0 < N - 2 * r := hResidual.1
  have hRoom : 2 * r < N := by omega
  have hWidth : (N - 2 * r + 1) + 2 * r = N + 1 := by omega
  have hK : 2 ≤ N - 2 * r + 1 := by omega
  refine ⟨hShape.1, hShape.2, ?_⟩
  exact corrected_crop_output_transport u (nextColumns (Crop p r) (N - 2 * r))
    (N + 1) r (N - 2 * r + 1) hu hWidth hK hShape.2 hPorts

#print axioms corrected_residual_output_transport
end P196.Direct196Nongrowth.UniformEvenResidualOutput
