import P196.Direct196Nongrowth.UniformEvenResidualOutput

open DecimalDigits FoldedDecimal DecimalZeroGap
open P196.Direct196Nongrowth.UniformEvenResidual
open P196.Direct196Nongrowth.CorrectedCropOutputTransport
set_option autoImplicit false
set_option Elab.async false

example
    (p u : Nat → Nat) (N r : Nat)
    (hu : Admissible (N + 1) u)
    (hResidual : CorrectedResidual p u N r)
    (hPorts : carry u r = 1 ∧ backCarry u (N + 1) r = 0 ∧ u r ≤ 8) :
    let M := N - 2 * r
    let v := nextColumns (Crop p r) M
    Admissible (M + 1) v ∧ BoundaryCorrected u v r (M + 1) ∧
      OutputTransport u v (N + 1) r (M + 1) := by
  exact P196.Direct196Nongrowth.UniformEvenResidualOutput.corrected_residual_output_transport p u N r hu hResidual hPorts

#print axioms P196.Direct196Nongrowth.UniformEvenResidualOutput.corrected_residual_output_transport
